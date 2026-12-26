import Target
import Mathlib

open Finset

-- Basic recurrence linking Target.shentu to subset sum counts.

private theorem prefix_stable (seed n i : ℕ) (hi : i ≤ n) :
    subsetPrefix seed (n + 1) i = subsetPrefix seed n i := by
  rw [subsetPrefix]
  simp [show i ≠ n + 1 by omega]

private theorem prefix_eq_of_le (seed n i : ℕ) (hi : i ≤ n) :
    subsetPrefix seed n i = subsetPrefix seed i i := by
  induction n with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0
    rfl
  | succ n ih =>
    by_cases h : i = n + 1
    · subst h; rfl
    · have hle : i ≤ n := by omega
      rw [prefix_stable _ _ _ hle, ih hle]

private theorem shentu_seed {n : ℕ} (hn : n ≤ 3) : shentu n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold shentu
    rw [subsetPrefix]
    simp [show n + 1 ≤ 3 by omega]

private def subsetsWithSum (a : ℕ → ℕ) (j t : ℕ) : Finset (Finset ℕ) :=
  (Finset.range j).powerset.filter (fun s => (∑ i ∈ s, a (i + 1)) = t)

private theorem mem_subsetsWithSum {a : ℕ → ℕ} {j t : ℕ} {s : Finset ℕ} :
    s ∈ subsetsWithSum a j t ↔ s ⊆ Finset.range j ∧ ∑ i ∈ s, a (i + 1) = t := by
  simp [subsetsWithSum]

private def F (j t : ℕ) : ℕ :=
  (subsetsWithSum shentu j t).card

private theorem shentu_eq_F (j : ℕ) (hj : 4 ≤ j) : shentu j = F (j - 1) j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  subst hm
  have he : shentu (m + 1) =
      ((Finset.range m).powerset.filter
        (fun s => (∑ i ∈ s, subsetPrefix 3 m (i + 1)) = m + 1)).card := by
    change subsetPrefix 3 (m + 1) (m + 1) = _
    rw [subsetPrefix]
    simp only [ite_true, show ¬ m + 1 ≤ 3 by omega, ite_false]
  rw [he, show m + 1 - 1 = m by omega]
  unfold F subsetsWithSum
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [← h.2]
    apply Finset.sum_congr rfl
    intro i hi
    symm
    exact prefix_eq_of_le 3 m (i + 1) (by have := mem_range.mp (h.1 hi); omega)
  · intro h
    refine ⟨h.1, ?_⟩
    rw [← h.2]
    apply Finset.sum_congr rfl
    intro i hi
    exact prefix_eq_of_le 3 m (i + 1) (by have := mem_range.mp (h.1 hi); omega)

private theorem count_split (a : ℕ → ℕ) (j t : ℕ) :
    (subsetsWithSum a (j + 1) t).card =
      (subsetsWithSum a j t).card +
        if a (j + 1) ≤ t then (subsetsWithSum a j (t - a (j + 1))).card else 0 := by
  classical
  let first := subsetsWithSum a j t
  let second := if a (j + 1) ≤ t then
      (subsetsWithSum a j (t - a (j + 1))).image (insert j) else ∅
  have hsplit : subsetsWithSum a (j + 1) t = first ∪ second := by
    ext s
    rw [mem_subsetsWithSum]
    by_cases h : a (j + 1) ≤ t
    · simp only [mem_union, second, ite_eq_left h, first, mem_subsetsWithSum, mem_image]
      constructor
      · intro hs
        by_cases hj : j ∈ s
        · right
          refine ⟨s.erase j, ⟨?_, ?_⟩, insert_erase hj⟩
          · intro i hi
            have hij := (mem_erase.mp hi).1
            have hlt := mem_range.mp (hs.1 (mem_of_mem_erase hi))
            exact mem_range.mpr (by omega)
          · have hsum := Finset.sum_erase_add (f := fun i => a (i + 1)) s hj
            rw [hs.2] at hsum
            omega
        · left
          refine ⟨?_, hs.2⟩
          intro i hi
          have hlt := mem_range.mp (hs.1 hi)
          have hne : i ≠ j := fun he => hj (he ▸ hi)
          exact mem_range.mpr (by omega)
      · rintro (⟨hs, ht⟩ | ⟨s', ⟨hs', ht⟩, rfl⟩)
        · exact ⟨hs.trans (range_mono (by omega)), ht⟩
        · have hj : j ∉ s' := fun hh => by simpa using hs' hh
          refine ⟨?_, ?_⟩
          · intro i hi
            rcases mem_insert.mp hi with rfl | hi
            · simp
            · exact range_mono (by omega) (hs' hi)
          · rw [sum_insert hj, ht]
            omega
    · simp only [second, ite_eq_right h, union_empty, first, mem_subsetsWithSum]
      constructor
      · intro hs
        refine ⟨?_, hs.2⟩
        intro i hi
        have hlt := mem_range.mp (hs.1 hi)
        have hne : i ≠ j := by
          intro he
          have hab := single_le_sum (f := fun i => a (i + 1))
            (fun _ _ => Nat.zero_le _) (he ▸ hi)
          rw [hs.2] at hab
          exact h hab
        exact mem_range.mpr (by omega)
      · exact fun hs => ⟨hs.1.trans (range_mono (by omega)), hs.2⟩
  have hdis : Disjoint first second := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hnot : j ∉ s := fun h => by
      have hs' := (mem_subsetsWithSum.mp hs).1 h
      simp at hs'
    by_cases h : a (j + 1) ≤ t
    · unfold second at ht
      rw [ite_eq_left h] at ht
      obtain ⟨u, _, rfl⟩ := mem_image.mp ht
      exact hnot (mem_insert_self _ _)
    · simp [second, h] at ht
  have hcard : second.card =
      if a (j + 1) ≤ t then (subsetsWithSum a j (t - a (j + 1))).card else 0 := by
    by_cases h : a (j + 1) ≤ t
    · simp only [second, ite_eq_left h]
      apply Finset.card_image_of_injOn
      intro s hs u hu he
      have hjs : j ∉ s := fun hh => by have := (mem_subsetsWithSum.mp hs).1 hh; simp at this
      have hju : j ∉ u := fun hh => by have := (mem_subsetsWithSum.mp hu).1 hh; simp at this
      have hh := congrArg (fun x => x.erase j) he
      simpa [hjs, hju] using hh
    · simp [second, h]
  rw [hsplit, card_union_of_disjoint hdis, hcard]

private theorem F_succ (j t : ℕ) :
    F (j + 1) t = F j t + if shentu (j + 1) ≤ t then F j (t - shentu (j + 1)) else 0 :=
  count_split shentu j t

private theorem F_mono_left {j k t : ℕ} (hjk : j ≤ k) : F j t ≤ F k t := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact le_rfl
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h; exact le_rfl
    · have hle : j ≤ k := by omega
      exact (ih hle).trans (by rw [F_succ]; omega)

private theorem F_eq_of_large_weights {j k t : ℕ} (hjk : j ≤ k)
    (hw : ∀ i, j < i → i ≤ k → t < shentu i) : F k t = F j t := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; rfl
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h; rfl
    · have hle : j ≤ k := by omega
      have hlt : t < shentu (k + 1) := hw (k + 1) (by omega) le_rfl
      rw [F_succ, ite_eq_right (by omega : ¬ shentu (k + 1) ≤ t), add_zero]
      exact ih hle (fun i hi1 hi2 => hw i hi1 (by omega))

private def totalWeight (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, shentu (i + 1)

private theorem F_zero_of_gt_total {j t : ℕ} (ht : totalWeight j < t) : F j t = 0 := by
  unfold F
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hsub, hsum⟩ := mem_subsetsWithSum.mp hs
  have hle : ∑ i ∈ s, shentu (i + 1) ≤ totalWeight j :=
    Finset.sum_le_sum_of_subset hsub
  omega

private theorem F_symm (j t : ℕ) (ht : t ≤ totalWeight j) :
    F j t = F j (totalWeight j - t) := by
  classical
  unfold F
  apply Finset.card_bij (fun s _ => Finset.range j \ s)
  · intro s hs
    obtain ⟨hsub, hsum⟩ := mem_subsetsWithSum.mp hs
    rw [mem_subsetsWithSum]
    refine ⟨Finset.sdiff_subset, ?_⟩
    have hadd := Finset.sum_sdiff hsub (f := fun i => shentu (i + 1))
    change (∑ i ∈ Finset.range j \ s, shentu (i + 1)) +
      (∑ i ∈ s, shentu (i + 1)) = totalWeight j at hadd
    omega
  · intro s1 hs1 s2 hs2 heq
    have hsub1 := (mem_subsetsWithSum.mp hs1).1
    have hsub2 := (mem_subsetsWithSum.mp hs2).1
    have := congrArg (fun u => Finset.range j \ u) heq
    simpa [Finset.sdiff_sdiff_eq_self hsub1, Finset.sdiff_sdiff_eq_self hsub2] using this
  · intro u hu
    obtain ⟨hsub, hsum⟩ := mem_subsetsWithSum.mp hu
    refine ⟨Finset.range j \ u, ?_, Finset.sdiff_sdiff_eq_self hsub⟩
    rw [mem_subsetsWithSum]
    refine ⟨Finset.sdiff_subset, ?_⟩
    have hadd := Finset.sum_sdiff hsub (f := fun i => shentu (i + 1))
    change (∑ i ∈ Finset.range j \ u, shentu (i + 1)) +
      (∑ i ∈ u, shentu (i + 1)) = totalWeight j at hadd
    omega

-- Step 0: Verified finite computation for the first 110 terms and F 110.

private def shentuStep (weight : ℕ) (table : List ℕ) : List ℕ :=
  List.zipWith (· + ·) table (List.replicate weight 0 ++ table)

private def shentuTable (limit : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate limit 0
  | n + 1 =>
    let table := shentuTable limit n
    let weight := if n + 1 ≤ 3 then n + 1 else table.getD (n + 1) 0
    shentuStep weight table

private def shentuFast (limit n : ℕ) : ℕ :=
  if n ≤ 3 then n else (shentuTable limit (n - 1)).getD n 0

private theorem shentuStep_length (weight : ℕ) (table : List ℕ) :
    (shentuStep weight table).length = table.length := by
  simp [shentuStep]

private theorem shentuTable_length (limit n : ℕ) :
    (shentuTable limit n).length = limit + 1 := by
  induction n with
  | zero => simp [shentuTable]
  | succ n ih => rw [shentuTable, shentuStep_length, ih]

private theorem shentuStep_getD {weight i : ℕ} {table : List ℕ} (hi : i < table.length) :
    (shentuStep weight table).getD i 0 =
      table.getD i 0 + if weight ≤ i then table.getD (i - weight) 0 else 0 := by
  simp only [shentuStep, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_append, List.length_replicate]
  by_cases h : i < weight
  · rw [ite_eq_left h, List.getElem?_replicate, ite_eq_left h,
      List.getElem?_eq_getElem hi, ite_eq_right (show ¬ weight ≤ i by omega)]
    rfl
  · rw [ite_eq_right h, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i - weight < table.length by omega),
      ite_eq_left (show weight ≤ i by omega)]
    rfl

private theorem shentuTable_spec {limit n : ℕ} (hn : n ≤ limit) {i : ℕ} (hi : i ≤ limit) :
    (shentuTable limit n).getD i 0 = F n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [shentuTable, F, subsetsWithSum, Finset.filter_singleton]
    | succ i =>
      have hik : i < limit := by omega
      simp [shentuTable, F, subsetsWithSum, List.getD_eq_getElem?_getD,
        Finset.filter_singleton, hik]
  | succ n ih =>
    rw [shentuTable, shentuStep_getD (by rw [shentuTable_length]; omega), F_succ]
    have hnl : n ≤ limit := by omega
    have hweight : (if n + 1 ≤ 3 then n + 1 else (shentuTable limit n).getD (n + 1) 0) =
        shentu (n + 1) := by
      split_ifs with h
      · exact (shentu_seed h).symm
      · rw [ih hnl hn, shentu_eq_F _ (by omega)]
        rfl
    rw [hweight, ih hnl hi]
    split_ifs
    · rw [ih hnl (by omega)]
    · rfl

private theorem shentuFast_spec {limit n : ℕ} (hn : n ≤ limit) :
    shentuFast limit n = shentu n := by
  unfold shentuFast
  split_ifs with h
  · exact (shentu_seed h).symm
  · rw [shentuTable_spec (by omega) hn, shentu_eq_F _ (by omega)]

private def wKnown110List : List ℕ :=
  [ 0, 1, 2, 3, 1, 2, 5, 6, 10, 11, 11, 15, 17, 19, 23,
    23, 27, 33, 36, 42, 46, 49, 56, 61, 66, 72, 78, 86, 96, 106,
    114, 123, 132, 143, 157, 170, 184, 198, 211, 229, 244, 259, 277, 293, 317,
    342, 362, 387, 407, 431, 464, 489, 521, 554, 583, 621, 657, 688, 728, 768,
    809, 859, 908, 954, 1006, 1054, 1104, 1166, 1224, 1288, 1355, 1416, 1490, 1564, 1631,
    1713, 1786, 1872, 1972, 2058, 2155, 2251, 2342, 2455, 2561, 2672, 2799, 2913, 3042, 3178,
    3302, 3443, 3589, 3724, 3887, 4052, 4213, 4390, 4559, 4728, 4925, 5117, 5315, 5526, 5728,
    5953, 6186, 6410, 6652, 6892, 7139 ]

private def wKnown110 (i : ℕ) : ℕ := wKnown110List.getD i 0

private theorem shentu_prefix_cert110 :
    ∀ i : Fin 111, shentuFast 110 i = wKnown110 i := by
  decide +kernel

private theorem shentu_eq_wKnown110 {i : ℕ} (hi : i ≤ 110) :
    shentu i = wKnown110 i := by
  rw [← shentuFast_spec hi]
  exact shentu_prefix_cert110 ⟨i, by omega⟩

private theorem computed_C0_total : totalWeight 110 = 171383 := by
  unfold totalWeight
  have hsum : ∑ i ∈ Finset.range 110, shentu (i + 1) =
      ∑ i ∈ Finset.range 110, wKnown110 (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact shentu_eq_wKnown110 (by have := mem_range.mp hi; omega)
  rw [hsum]
  decide +kernel

private theorem computed_C0_w110 : shentu 110 = 7139 := by
  rw [shentu_eq_wKnown110 le_rfl]
  decide

private theorem computed_C0_max {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 110) :
    shentu i ≤ 7139 := by
  have h : ∀ k : Fin 111, 1 ≤ k.val → wKnown110 k.val ≤ 7139 := by decide
  rw [shentu_eq_wKnown110 hi2]
  exact h ⟨i, by omega⟩ hi1

private theorem computed_C4_gt {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 110) :
    n < shentu n := by
  have h : ∀ k : Fin 111, 8 ≤ k.val → k.val < wKnown110 k.val := by decide
  rw [shentu_eq_wKnown110 hn2]
  exact h ⟨n, by omega⟩ hn1

private theorem computed_C4_sq {n : ℕ} (hn1 : 105 ≤ n) (hn2 : n ≤ 110) :
    n * n ≤ 2 * shentu n := by
  have h : ∀ k : Fin 111, 105 ≤ k.val → k.val * k.val ≤ 2 * wKnown110 k.val := by decide
  rw [shentu_eq_wKnown110 hn2]
  exact h ⟨n, by omega⟩ hn1

private theorem computed_C5_ratio {n : ℕ} (hn1 : 78 ≤ n) (hn2 : n ≤ 104) :
    2 * shentu (n + 1) ^ 8 ≤ 3 * shentu n ^ 8 := by
  have h : ∀ k : Fin 105, 78 ≤ k.val →
      2 * wKnown110 (k.val + 1) ^ 8 ≤ 3 * wKnown110 k.val ^ 8 := by decide
  rw [shentu_eq_wKnown110 (by omega : n + 1 ≤ 110), shentu_eq_wKnown110 (by omega : n ≤ 110)]
  exact h ⟨n, by omega⟩ hn1

-- Kronecker radix packing for F 110 on 0 <= t <= 85692 (bits = 111, cap = 85693).

private def subsetCount (a : ℕ → ℕ) (n i : ℕ) : ℕ :=
  (subsetsWithSum a n i).card

private theorem subsetCount_le (a : ℕ → ℕ) (n i : ℕ) : subsetCount a n i ≤ 2 ^ n := by
  unfold subsetCount subsetsWithSum
  exact (card_filter_le _ _).trans (by simp)

private theorem ofDigits_map_range (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits b ((List.range n).map f) = ∑ i ∈ range n, f i * b ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp [mul_comm]

private theorem packed_product_eq_digits (b : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    ∏ j ∈ range n, (1 + b ^ a (j + 1)) =
      Nat.ofDigits b ((List.range ((∑ j ∈ range n, a (j + 1)) + 1)).map (subsetCount a n)) := by
  let wt (s : Finset ℕ) := ∑ j ∈ s, a (j + 1)
  have hmap : ∀ s ∈ (range n).powerset, wt s ∈ range (wt (range n) + 1) := by
    intro s hs
    have hle : wt s ≤ wt (range n) := sum_le_sum_of_subset (mem_powerset.mp hs)
    exact mem_range.mpr (by omega)
  rw [ofDigits_map_range]
  change ∏ j ∈ range n, (1 + b ^ a (j + 1)) =
    ∑ i ∈ range (wt (range n) + 1), subsetCount a n i * b ^ i
  calc
    _ = ∑ s ∈ (range n).powerset, b ^ wt s := by
      simp only [add_comm 1 (b ^ _), prod_add_one, Finset.prod_pow_eq_pow_sum, wt]
    _ = ∑ i ∈ range (wt (range n) + 1),
          ∑ s ∈ (range n).powerset with wt s = i, b ^ wt s :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ s ∈ (range n).powerset with wt s = i, b ^ i := by
          apply sum_congr rfl
          intro s hs
          rw [(mem_filter.mp hs).2]
        _ = _ := by simp [subsetCount, subsetsWithSum, wt, sum_const, smul_eq_mul]

private theorem packed_getD_ofDigits {b : ℕ} {l : List ℕ} (hb : 1 < b)
    (hd : ∀ v ∈ l, v < b) (i : ℕ) :
    Nat.ofDigits b l / b ^ i % b = l.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by omega) l hd, Nat.ofDigits_mod_eq_head!]
  have hhead : (l.drop i).head! = l.getD i 0 := by
    clear hd
    induction i generalizing l with
    | zero => cases l <;> rfl
    | succ i ih =>
      cases l with
      | nil => rfl
      | cons a l =>
        rw [List.drop_succ_cons, List.getD_cons_succ]
        exact ih
  rw [hhead]
  apply Nat.mod_eq_of_lt
  by_cases hi : i < l.length
  · have hm : l[i] ∈ l := List.getElem_mem hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hd _ hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
    simpa using (show 0 < b by omega)

private theorem packed_product_digit {a : ℕ → ℕ} {b n i : ℕ} (hb : 2 ^ n < b) :
    (∏ j ∈ range n, (1 + b ^ a (j + 1))) / b ^ i % b = subsetCount a n i := by
  have hbase : 1 < b := by
    have hp : 0 < 2 ^ n := by positivity
    omega
  let total := ∑ j ∈ range n, a (j + 1)
  rw [packed_product_eq_digits]
  change Nat.ofDigits b ((List.range (total + 1)).map (subsetCount a n)) / b ^ i % b = _
  rw [packed_getD_ofDigits hbase (fun v hv => ?_) i]
  · by_cases hi : i ≤ total
    · simp [List.getD_eq_getElem?_getD, show i < total + 1 by omega]
    · have he : subsetsWithSum a n i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨hsub, hsum⟩ := mem_subsetsWithSum.mp hs
        have hh : ∑ j ∈ s, a (j + 1) ≤ total := sum_le_sum_of_subset hsub
        omega
      simp [subsetCount, he, List.getD_eq_getElem?_getD, show ¬ i < total + 1 by omega]
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact (subsetCount_le _ _ _).trans_lt hb

private def packedValue (a : ℕ → ℕ) (bits cap : ℕ) : ℕ → ℕ
  | 0 => 1 % (1 <<< (bits * cap))
  | n + 1 =>
    let prev := packedValue a bits cap n
    let w := a (n + 1)
    if cap ≤ w then prev
    else (prev + (prev <<< (bits * w))) % (1 <<< (bits * cap))

private theorem packedValue_spec (a : ℕ → ℕ) (bits cap n : ℕ) :
    packedValue a bits cap n = (∏ j ∈ range n, (1 + (2 ^ bits) ^ a (j + 1))) % (2 ^ bits) ^ cap := by
  induction n with
  | zero => simp [packedValue, Nat.shiftLeft_eq, pow_mul]
  | succ n ih =>
    rw [packedValue, ih, Finset.prod_range_succ]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
    by_cases hw : cap ≤ a (n + 1)
    · rw [ite_eq_left hw]
      have hd : (2 ^ bits) ^ cap ∣ (2 ^ bits) ^ a (n + 1) := pow_dvd_pow _ hw
      rw [Nat.mul_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero,
        Nat.mod_mod, ← Nat.mul_mod]
      simp
    · rw [ite_eq_right hw, ← mul_one_add]
      rw [Nat.mul_mod, Nat.mod_mod]
      symm
      exact Nat.mul_mod _ _ _

private theorem packedValue_digit {a : ℕ → ℕ} {bits cap n i : ℕ}
    (hbits : n < bits) (hi : i < cap) :
    (packedValue a bits cap n >>> (bits * i)) % (1 <<< bits) = subsetCount a n i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, pow_mul, packedValue_spec]
  let v := ∏ j ∈ range n, (1 + (2 ^ bits) ^ a (j + 1))
  have hmod : v % (2 ^ bits) ^ cap % (2 ^ bits) ^ (i + 1) = v % (2 ^ bits) ^ (i + 1) :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
  rw [pow_succ] at hmod
  have hd := congrArg (fun x => x / (2 ^ bits) ^ i) hmod
  simp only [Nat.mod_mul_right_div_self] at hd
  exact hd.trans (packed_product_digit (Nat.pow_lt_pow_right (by norm_num) hbits))

private def packed110 : ℕ := packedValue wKnown110 111 85693 110

private def extract111 (code i : ℕ) : ℕ :=
  (code >>> (111 * i)) % (1 <<< 111)

private theorem subsetCount_wKnown110_eq_F (t : ℕ) :
    subsetCount wKnown110 110 t = F 110 t := by
  unfold subsetCount F subsetsWithSum
  apply congrArg Finset.card
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor <;> intro ⟨hsub, hsum⟩ <;> refine ⟨hsub, ?_⟩ <;> rw [← hsum] <;>
    apply Finset.sum_congr rfl <;> intro i hi
  · exact shentu_eq_wKnown110 (i := i + 1) (by have := mem_range.mp (hsub hi); omega)
  · exact (shentu_eq_wKnown110 (i := i + 1) (by have := mem_range.mp (hsub hi); omega)).symm

private theorem extract111_packed110 {t : ℕ} (ht : t < 85693) :
    extract111 packed110 t = F 110 t := by
  unfold extract111 packed110
  rw [packedValue_digit (by omega : 110 < 111) ht, subsetCount_wKnown110_eq_F]

private def checkLocal110 (code t : ℕ) : Bool :=
  if t ≤ 85691 then
    let c0 := extract111 code 0
    let c1 := extract111 code 1
    decide (c0 ≤ c1 ∧
      (t ≤ 104 → c1 ≤ c0 + 225) ∧
      (105 ≤ t → 100 * c1 ≤ 105 * c0) ∧
      (105 ≤ t → t ≤ 20000 → t * t ≤ 2 * c0))
  else true

private def compactRange110 (code start : ℕ) : ℕ → Bool
  | 0 => checkLocal110 code start
  | d + 1 =>
    compactRange110 (code % (1 <<< (111 * (2 ^ d + 1)))) start d &&
      compactRange110 (code >>> (111 * 2 ^ d)) (start + 2 ^ d) d

private theorem extract111_reduce {code len i : ℕ} (hi : i < len) :
    extract111 (code % (1 <<< (111 * len))) i = extract111 code i := by
  unfold extract111
  simp only [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, pow_mul]
  have he : code % (2 ^ 111) ^ len % (2 ^ 111) ^ (i + 1) = code % (2 ^ 111) ^ (i + 1) :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
  rw [pow_succ (2 ^ 111) i] at he
  have hd := congrArg (fun x => x / (2 ^ 111) ^ i) he
  simpa only [Nat.mod_mul_right_div_self] using hd

private theorem extract111_shift (code k i : ℕ) :
    extract111 (code >>> (111 * k)) i = extract111 code (k + i) := by
  unfold extract111
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]

private theorem compactRange110_spec {code start depth t : ℕ}
    (h : compactRange110 code start depth = true)
    (hl : start ≤ t) (hu : t < start + 2 ^ depth) (ht : t ≤ 85691) :
    let c0 := extract111 code (t - start)
    let c1 := extract111 code (t - start + 1)
    c0 ≤ c1 ∧
      (t ≤ 104 → c1 ≤ c0 + 225) ∧
      (105 ≤ t → 100 * c1 ≤ 105 * c0) ∧
      (105 ≤ t → t ≤ 20000 → t * t ≤ 2 * c0) := by
  induction depth generalizing code start with
  | zero =>
    have hts : t = start := by omega
    subst hts
    simp only [compactRange110, checkLocal110, ht, ite_true, decide_eq_true_eq] at h
    simpa only [Nat.sub_self, zero_add] using h
  | succ d ih =>
    simp only [compactRange110, Bool.and_eq_true] at h
    by_cases hmid : t < start + 2 ^ d
    · have res := ih h.1 hl hmid
      have h0 : extract111 (code % (1 <<< (111 * (2 ^ d + 1)))) (t - start) =
          extract111 code (t - start) := extract111_reduce (by omega)
      have h1 : extract111 (code % (1 <<< (111 * (2 ^ d + 1)))) (t - start + 1) =
          extract111 code (t - start + 1) := extract111_reduce (by omega)
      simpa only [h0, h1] using res
    · have res := ih h.2 (by omega) (by rw [pow_succ] at hu; omega)
      have h0 : extract111 (code >>> (111 * 2 ^ d)) (t - (start + 2 ^ d)) =
          extract111 code (t - start) := by
        rw [extract111_shift]
        congr 1; omega
      have h1 : extract111 (code >>> (111 * 2 ^ d)) (t - (start + 2 ^ d) + 1) =
          extract111 code (t - start + 1) := by
        rw [extract111_shift]
        congr 1; omega
      simpa only [h0, h1] using res

private theorem packed110_cert : compactRange110 packed110 0 17 = true := by
  decide +kernel

private theorem F110_half_props {t : ℕ} (ht : t ≤ 85691) :
    F 110 t ≤ F 110 (t + 1) ∧
      (t ≤ 104 → F 110 (t + 1) ≤ F 110 t + 225) ∧
      (105 ≤ t → 100 * F 110 (t + 1) ≤ 105 * F 110 t) ∧
      (105 ≤ t → t ≤ 20000 → t * t ≤ 2 * F 110 t) := by
  have res := compactRange110_spec packed110_cert (Nat.zero_le t) (by omega) ht
  simpa only [Nat.sub_zero, extract111_packed110 (by omega : t < 85693),
    extract111_packed110 (by omega : t + 1 < 85693)] using res

private theorem computed_C1_zero : F 110 0 = 1 := by
  have h : extract111 packed110 0 = 1 := by decide +kernel
  rw [← extract111_packed110 (by omega : 0 < 85693), h]

private theorem computed_C1_step {t : ℕ} (ht : t ≤ 104) :
    F 110 (t + 1) ≤ F 110 t + 225 :=
  (F110_half_props (by omega)).2.1 ht

private theorem computed_C2 {t : ℕ} (ht1 : 105 ≤ t) (ht2 : t ≤ 20000) :
    t * t ≤ 2 * F 110 t :=
  (F110_half_props (by omega)).2.2.2 ht1 ht2

private theorem computed_C3_all {t : ℕ} (ht : 105 ≤ t) :
    100 * F 110 (t + 1) ≤ 105 * F 110 t := by
  by_cases h1 : t ≤ 85691
  · exact (F110_half_props h1).2.2.1 ht
  · by_cases h2 : t < 171383
    · let u := 171382 - t
      have hu : u ≤ 85691 := by omega
      have hmono := (F110_half_props hu).1
      have hsym1 : F 110 (t + 1) = F 110 u := by
        rw [F_symm 110 (t + 1) (by rw [computed_C0_total]; omega), computed_C0_total]
        exact congrArg (F 110) (by omega)
      have hsym0 : F 110 t = F 110 (u + 1) := by
        rw [F_symm 110 t (by rw [computed_C0_total]; omega), computed_C0_total]
        exact congrArg (F 110) (by omega)
      rw [hsym1, hsym0]
      omega
    · have hzero : F 110 (t + 1) = 0 :=
        F_zero_of_gt_total (by rw [computed_C0_total]; omega)
      rw [hzero]
      omega

-- Rational bounds and synchronous induction for j >= 110.

private def qRat : ℚ := 53 / 50

private def U (j : ℕ) : ℚ :=
  21 / 20 + 3000 * ∑ i ∈ Finset.Icc 111 j, ((i : ℚ) ^ 4)⁻¹

private theorem U_110 : U 110 = 21 / 20 := by
  simp [U]

private theorem U_ge_one (j : ℕ) : (1 : ℚ) ≤ U j := by
  unfold U
  have hsum : (0 : ℚ) ≤ ∑ i ∈ Finset.Icc 111 j, ((i : ℚ) ^ 4)⁻¹ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  linarith

private theorem U_succ (j : ℕ) (hj : 110 ≤ j) :
    U (j + 1) = U j + 3000 / ((j + 1 : ℚ) ^ 4) := by
  unfold U
  have hIcc : Finset.Icc 111 (j + 1) = insert (j + 1) (Finset.Icc 111 j) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  push_cast
  ring

private theorem U_mono {j : ℕ} (hj : 110 ≤ j) : U j ≤ U (j + 1) := by
  rw [U_succ j hj]
  have : (0 : ℚ) ≤ 3000 / ((j + 1 : ℚ) ^ 4) := by positivity
  linarith

private theorem inv_pow4_lt_telescope (i : ℕ) (hi : 2 ≤ i) :
    ((i : ℚ) ^ 4)⁻¹ < (1 / 3 : ℚ) * ((((i - 1 : ℕ) : ℚ) ^ 3)⁻¹ - ((i : ℚ) ^ 3)⁻¹) := by
  have hiq : (2 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi
  have hm1 : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  rw [hm1]
  have hpos1 : (0 : ℚ) < (i : ℚ) := by linarith
  have hpos2 : (0 : ℚ) < (i : ℚ) - 1 := by linarith
  have hpos3 : (0 : ℚ) < 3 * ((i : ℚ) - 1) ^ 3 * (i : ℚ) ^ 4 := by positivity
  have hdiff : (1 / 3 : ℚ) * ((((i : ℚ) - 1) ^ 3)⁻¹ - ((i : ℚ) ^ 3)⁻¹) - ((i : ℚ) ^ 4)⁻¹ =
      (6 * (i : ℚ) ^ 2 - 8 * (i : ℚ) + 3) / (3 * ((i : ℚ) - 1) ^ 3 * (i : ℚ) ^ 4) := by
    field_simp; ring
  have hnum : (0 : ℚ) < 6 * (i : ℚ) ^ 2 - 8 * (i : ℚ) + 3 := by nlinarith
  have hdiv : (0 : ℚ) <
      (6 * (i : ℚ) ^ 2 - 8 * (i : ℚ) + 3) / (3 * ((i : ℚ) - 1) ^ 3 * (i : ℚ) ^ 4) :=
    div_pos hnum hpos3
  linarith

private theorem sum_inv_pow4_lt (j : ℕ) (hj : 110 ≤ j) :
    ∑ i ∈ Finset.Icc 111 j, ((i : ℚ) ^ 4)⁻¹ ≤
      (1 / 3 : ℚ) * (((110 : ℚ) ^ 3)⁻¹ - ((j : ℚ) ^ 3)⁻¹) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 111 (k + 1) = insert (k + 1) (Finset.Icc 111 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := (inv_pow4_lt_telescope (k + 1) (by omega)).le
    have hsub : (k + 1 - 1 : ℕ) = k := by omega
    rw [hsub] at hstep
    linarith

private theorem U_lt_1051 (j : ℕ) (hj : 110 ≤ j) : U j < 1051 / 1000 := by
  unfold U
  have h1 := sum_inv_pow4_lt j hj
  have hpos : (0 : ℚ) < ((j : ℚ) ^ 3)⁻¹ := by
    have : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    positivity
  have h2 : ∑ i ∈ Finset.Icc 111 j, ((i : ℚ) ^ 4)⁻¹ < (1 / 3 : ℚ) * ((110 : ℚ) ^ 3)⁻¹ := by
    linarith
  have hR3 : (21 / 20 : ℚ) + 3000 * ((1 / 3 : ℚ) * ((110 : ℚ) ^ 3)⁻¹) < 1051 / 1000 := by
    norm_num
  linarith

private theorem U_lt_qRat (j : ℕ) (hj : 110 ≤ j) : U j < qRat := by
  have h1 := U_lt_1051 j hj
  unfold qRat
  linarith

private theorem R1_bound : qRat ^ 8 / 2 < 5 / 6 := by
  unfold qRat; norm_num

private theorem R2_bound_fin : (1 : ℚ) < ∑ r : Fin 8, (1 - qRat ^ (r.val + 1) / 2) ^ 2 := by
  rw [Fin.sum_univ_eight]
  unfold qRat
  norm_num

private theorem R4_bound : ((1051 / 1000 : ℚ) ^ 8) < 3 / 2 := by
  norm_num

private def maxW (j : ℕ) : ℕ :=
  (Finset.Icc 1 j).sup shentu

private def H (j : ℕ) : ℚ :=
  max (20000 : ℚ) ((6 / 5 : ℚ) * (maxW j : ℚ))

private theorem le_maxW {j i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ j) :
    shentu i ≤ maxW j :=
  Finset.le_sup (f := shentu) (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)

private theorem exists_eq_maxW {j : ℕ} (hj : 1 ≤ j) :
    ∃ h ∈ Finset.Icc 1 j, shentu h = maxW j := by
  have hne : (Finset.Icc 1 j).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩⟩
  obtain ⟨h, hh, heq⟩ := Finset.exists_mem_eq_sup _ hne shentu
  exact ⟨h, hh, heq.symm⟩

private theorem maxW_110 : maxW 110 = 7139 := by
  apply le_antisymm
  · exact Finset.sup_le (fun i hi => computed_C0_max (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  · rw [← computed_C0_w110]
    exact le_maxW (by omega) le_rfl

private theorem H_110 : H 110 = 20000 := by
  unfold H
  rw [maxW_110]
  norm_num

private def IndState (j : ℕ) : Prop :=
  (∀ i, 110 ≤ i → i ≤ j → (i : ℚ) ^ 2 / 2 ≤ (shentu i : ℚ)) ∧
  (∀ i, 111 ≤ i → i ≤ j → (shentu i : ℚ) ≤ qRat * (shentu (i - 1) : ℚ)) ∧
  (∀ t, 105 ≤ t → (F j (t + 1) : ℚ) ≤ U j * (F j t : ℚ)) ∧
  (∀ t : ℕ, 105 ≤ t → (t : ℚ) ≤ H j → (t : ℚ) ^ 2 / 2 ≤ (F j t : ℚ))

private theorem IndState_base : IndState 110 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    have hi : i = 110 := by omega
    subst hi
    have hsq : (110 : ℚ) * 110 ≤ 2 * (shentu 110 : ℚ) := by
      exact_mod_cast computed_C4_sq (by omega) le_rfl
    linarith
  · intro i hi1 hi2; omega
  · intro t ht
    rw [U_110]
    have hC3 : (100 : ℚ) * (F 110 (t + 1) : ℚ) ≤ 105 * (F 110 t : ℚ) := by
      exact_mod_cast computed_C3_all ht
    linarith
  · intro t ht1 ht2
    rw [H_110] at ht2
    have ht_nat : t ≤ 20000 := by exact_mod_cast ht2
    have hC2 : (t : ℚ) * (t : ℚ) ≤ 2 * (F 110 t : ℚ) := by
      exact_mod_cast computed_C2 ht1 ht_nat
    linarith

private theorem step1_ab {j : ℕ} (hj : 110 ≤ j) (hI : IndState j) :
    ((j + 1 : ℕ) : ℚ) ^ 2 / 2 ≤ (shentu (j + 1) : ℚ) ∧
      (shentu (j + 1) : ℚ) ≤ qRat * (shentu j : ℚ) := by
  rcases hI with ⟨ha, _, hc, hd⟩
  have haj : (j : ℚ) ^ 2 / 2 ≤ (shentu j : ℚ) := ha j hj le_rfl
  have hmax : (shentu j : ℚ) ≤ (maxW j : ℚ) := by
    exact_mod_cast le_maxW (by omega : 1 ≤ j) le_rfl
  have hHj : ((j + 1 : ℕ) : ℚ) ≤ H j := by
    have hjq : (110 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
    have h65 : (6 / 5 : ℚ) * (shentu j : ℚ) ≤ H j := by
      unfold H
      exact le_trans (by linarith) (le_max_right _ _)
    push_cast
    nlinarith
  have hFj : F j (j + 1) = shentu (j + 1) := by
    rw [shentu_eq_F (j + 1) (by omega)]
    rfl
  have ha_next : ((j + 1 : ℕ) : ℚ) ^ 2 / 2 ≤ (shentu (j + 1) : ℚ) := by
    rw [← hFj]
    exact hd (j + 1) (by omega) hHj
  have hj_lt_wj : j < shentu j := by
    have hjq : (110 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
    have : (j : ℚ) < (shentu j : ℚ) := by nlinarith
    exact_mod_cast this
  have hFjj : F j j = shentu j := by
    rw [F_eq_of_large_weights (show j - 1 ≤ j by omega) (fun i hi1 hi2 => by
      have hi : i = j := by omega
      subst hi; exact hj_lt_wj), ← shentu_eq_F j (by omega)]
  have hb_next : (shentu (j + 1) : ℚ) ≤ qRat * (shentu j : ℚ) := by
    have hc_j := hc j (by omega)
    rw [hFj, hFjj] at hc_j
    have hUq := U_lt_qRat j hj
    have hw_pos : (0 : ℚ) < (shentu j : ℚ) := by
      exact_mod_cast (show 0 < shentu j by omega)
    nlinarith
  exact ⟨ha_next, hb_next⟩

private theorem step2_c {j : ℕ} (hj : 110 ≤ j) (hI : IndState j)
    (ha_next : ((j + 1 : ℕ) : ℚ) ^ 2 / 2 ≤ (shentu (j + 1) : ℚ))
    (hb_next : (shentu (j + 1) : ℚ) ≤ qRat * (shentu j : ℚ)) :
    ∀ t, 105 ≤ t → (F (j + 1) (t + 1) : ℚ) ≤ U (j + 1) * (F (j + 1) t : ℚ) := by
  rcases hI with ⟨ha, _, hc, hd⟩
  intro t ht
  set w := shentu (j + 1)
  have hUmono : U j ≤ U (j + 1) := U_mono hj
  have hU1 : (1 : ℚ) ≤ U j := U_ge_one j
  have hG1 : (F j (t + 1) : ℚ) ≤ U j * (F j t : ℚ) := hc t ht
  have hF_nonneg : (0 : ℚ) ≤ (F (j + 1) t : ℚ) := by positivity
  by_cases hcase1 : w + 105 ≤ t
  · have h1 : w ≤ t := by omega
    have h2 : w ≤ t + 1 := by omega
    have hsub : t + 1 - w = (t - w) + 1 := by omega
    have hG2 : (F j (t - w + 1) : ℚ) ≤ U j * (F j (t - w) : ℚ) := hc (t - w) (by omega)
    rw [F_succ j (t + 1), F_succ j t, ite_eq_left h2, ite_eq_left h1, hsub]
    push_cast
    nlinarith
  · by_cases hcase2 : t + 1 < w
    · have h1 : ¬ w ≤ t := by omega
      have h2 : ¬ w ≤ t + 1 := by omega
      rw [F_succ j (t + 1), F_succ j t, ite_eq_right h2, ite_eq_right h1, add_zero, add_zero]
      nlinarith
    · -- Middle window: w <= t + 1 and t < w + 105
      have hlarge : ∀ i, 110 < i → i ≤ j → ∀ u, u ≤ 105 → u < shentu i := by
        intro i hi1 hi2 u hu
        have hai := ha i (by omega) hi2
        have hiq : (111 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (show 111 ≤ i by omega)
        have : (105 : ℚ) < (shentu i : ℚ) := by nlinarith
        have hlt : 105 < shentu i := by exact_mod_cast this
        omega
      have hdiff_le : (F (j + 1) (t + 1) : ℚ) ≤ U j * (F (j + 1) t : ℚ) + 225 := by
        by_cases htw : w ≤ t
        · set s := t - w
          have hs_le : s ≤ 104 := by omega
          have hsub : t + 1 - w = s + 1 := by omega
          have hGs : F j s = F 110 s :=
            F_eq_of_large_weights hj (fun i hi1 hi2 => hlarge i hi1 hi2 s (by omega))
          have hGs1 : F j (s + 1) = F 110 (s + 1) :=
            F_eq_of_large_weights hj (fun i hi1 hi2 => hlarge i hi1 hi2 (s + 1) (by omega))
          have hC1 : (F 110 (s + 1) : ℚ) ≤ (F 110 s : ℚ) + 225 := by
            exact_mod_cast computed_C1_step hs_le
          have hFs_nn : (0 : ℚ) ≤ (F 110 s : ℚ) := by positivity
          rw [F_succ j (t + 1), F_succ j t, ite_eq_left (by omega : w ≤ t + 1),
            ite_eq_left htw, hsub, hGs, hGs1]
          have hUFs : (F 110 s : ℚ) ≤ U j * (F 110 s : ℚ) := by
            have hmul := mul_le_mul_of_nonneg_right hU1 hFs_nn
            rwa [one_mul] at hmul
          push_cast
          linarith
        · have htw1 : t + 1 = w := by omega
          have hG0 : F j 0 = F 110 0 :=
            F_eq_of_large_weights hj (fun i hi1 hi2 => hlarge i hi1 hi2 0 (by omega))
          rw [F_succ j (t + 1), F_succ j t, ite_eq_left (by omega : w ≤ t + 1),
            ite_eq_right htw, add_zero, show t + 1 - w = 0 by omega, hG0, computed_C1_zero]
          push_cast
          linarith
      -- Absorb 225 via (U (j+1) - U j) * F (j+1) t >= 300
      have hwj : (j : ℚ) ^ 2 / 2 ≤ (shentu j : ℚ) := ha j hj le_rfl
      have hjq : (110 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      have hmax : (shentu j : ℚ) ≤ (maxW j : ℚ) := by
        exact_mod_cast le_maxW (by omega : 1 ≤ j) le_rfl
      have ht_le_Hj : (t : ℚ) ≤ H j := by
        have ht_w : (t : ℚ) ≤ (w : ℚ) + 104 := by exact_mod_cast (show t ≤ w + 104 by omega)
        have h65 : (6 / 5 : ℚ) * (shentu j : ℚ) ≤ H j := by
          unfold H
          exact le_trans (by linarith) (le_max_right _ _)
        unfold qRat at hb_next
        nlinarith
      have hGt_lb : (t : ℚ) ^ 2 / 2 ≤ (F j t : ℚ) := hd t ht ht_le_Hj
      have hF_ge_G : (F j t : ℚ) ≤ (F (j + 1) t : ℚ) := by
        exact_mod_cast F_mono_left (Nat.le_succ j)
      have ht_ge_w1 : ((j + 1 : ℕ) : ℚ) ^ 2 / 2 - 1 ≤ (t : ℚ) := by
        have : (w : ℚ) - 1 ≤ (t : ℚ) := by
          have hnat : w ≤ t + 1 := by omega
          have hq : (w : ℚ) ≤ (t : ℚ) + 1 := by exact_mod_cast hnat
          linarith
        linarith
      have hj1q : (111 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show 111 ≤ j + 1 by omega)
      have hF_ge_j4 : ((j + 1 : ℕ) : ℚ) ^ 4 / 10 ≤ (F (j + 1) t : ℚ) := by
        have hsq : ((j + 1 : ℕ) : ℚ) ^ 4 / 10 ≤ (t : ℚ) ^ 2 / 2 := by
          have haux : ((j + 1 : ℕ) : ℚ) ^ 4 / 10 ≤ (((j + 1 : ℕ) : ℚ) ^ 2 / 2 - 1) ^ 2 / 2 := by
            set x : ℚ := ((j + 1 : ℕ) : ℚ)
            have hx2 : (12321 : ℚ) ≤ x ^ 2 := by nlinarith
            have hdiff : (x ^ 2 / 2 - 1) ^ 2 / 2 - x ^ 4 / 10 = ((x ^ 2 - 10) ^ 2 - 80) / 40 := by ring
            have hsq_ge : (12311 : ℚ) ^ 2 ≤ (x ^ 2 - 10) ^ 2 := by nlinarith
            linarith
          have hpos : (0 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) ^ 2 / 2 - 1 := by nlinarith
          nlinarith
        linarith
      have hstep_gain : (225 : ℚ) ≤ (U (j + 1) - U j) * (F (j + 1) t : ℚ) := by
        rw [U_succ j hj]
        have hpos : (0 : ℚ) < ((j + 1 : ℚ) ^ 4) := by positivity
        have hcast : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; rfl
        rw [hcast] at hF_ge_j4
        have h300 : (300 : ℚ) ≤ 3000 / ((j : ℚ) + 1) ^ 4 * (F (j + 1) t : ℚ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
          linarith
        linarith
      linarith

private theorem ratio_pow_bound {j p : ℕ}
    (hb : ∀ i, 111 ≤ i → i ≤ j → (shentu i : ℚ) ≤ qRat * (shentu (i - 1) : ℚ))
    (hp : 110 ≤ p) :
    ∀ r : ℕ, p + r ≤ j → (shentu (p + r) : ℚ) ≤ qRat ^ r * (shentu p : ℚ) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hpr
    have hstep := hb (p + r + 1) (by omega) hpr
    have hsub : p + r + 1 - 1 = p + r := by omega
    rw [hsub] at hstep
    have hr := ih (by omega)
    have hq_nn : (0 : ℚ) ≤ qRat := by unfold qRat; norm_num
    calc
      (shentu (p + (r + 1)) : ℚ) = (shentu (p + r + 1) : ℚ) := by rfl
      _ ≤ qRat * (shentu (p + r) : ℚ) := hstep
      _ ≤ qRat * (qRat ^ r * (shentu p : ℚ)) :=
          mul_le_mul_of_nonneg_left hr hq_nn
      _ = qRat ^ (r + 1) * (shentu p : ℚ) := by ring

private theorem F_ge_sum_large_shifts {j t : ℕ} {idx : Fin 8 → ℕ}
    (hidx_inj : Function.Injective idx)
    (hidx_range : ∀ r : Fin 8, 1 ≤ idx r ∧ idx r ≤ j)
    (hidx_big : ∀ r : Fin 8, t < 2 * shentu (idx r))
    (hidx_le : ∀ r : Fin 8, shentu (idx r) ≤ t) :
    ∑ r : Fin 8, F j (t - shentu (idx r)) ≤ F j t := by
  classical
  let fam (r : Fin 8) : Finset (Finset ℕ) :=
    (subsetsWithSum shentu j (t - shentu (idx r))).image (insert (idx r - 1))
  have hsub : (Finset.univ.biUnion fam) ⊆ subsetsWithSum shentu j t := by
    intro s hs
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu_sub, hu_sum⟩ := mem_subsetsWithSum.mp hu
    have h1 := (hidx_range r).1
    have h2 := (hidx_range r).2
    have hbig := hidx_big r
    have hle := hidx_le r
    have hnot : idx r - 1 ∉ u := by
      intro hmem
      have hterm := Finset.single_le_sum (f := fun i => shentu (i + 1))
        (fun _ _ => Nat.zero_le _) hmem
      rw [show idx r - 1 + 1 = idx r by omega, hu_sum] at hterm
      omega
    rw [mem_subsetsWithSum]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (by omega)
      · exact hu_sub hx
    · rw [Finset.sum_insert hnot, show idx r - 1 + 1 = idx r by omega, hu_sum]
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8))) fam := by
    intro r1 _ r2 _ hne
    change Disjoint (fam r1) (fam r2)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hs_mem : s ∈ subsetsWithSum shentu j t :=
      hsub (Finset.mem_biUnion.mpr ⟨r1, Finset.mem_univ _, hs1⟩)
    have hs_sum := (mem_subsetsWithSum.mp hs_mem).2
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨u2, _, heq⟩ := Finset.mem_image.mp hs2
    have hm1 : idx r1 - 1 ∈ insert (idx r1 - 1) u1 := Finset.mem_insert_self _ _
    have hm2 : idx r2 - 1 ∈ insert (idx r1 - 1) u1 := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hneq_idx : idx r1 - 1 ≠ idx r2 - 1 := by
      intro he
      have h1 := (hidx_range r1).1
      have h2 := (hidx_range r2).1
      exact hne (hidx_inj (by omega))
    have hpair : ({idx r1 - 1, idx r2 - 1} : Finset ℕ) ⊆ insert (idx r1 - 1) u1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm1
      · rw [Finset.mem_singleton.mp hx]; exact hm2
    have hr1 := (hidx_range r1).1
    have hr2 := (hidx_range r2).1
    have hsum_pair := Finset.sum_le_sum_of_subset (f := fun i => shentu (i + 1)) hpair
    rw [Finset.sum_pair hneq_idx,
      show idx r1 - 1 + 1 = idx r1 by omega,
      show idx r2 - 1 + 1 = idx r2 by omega, hs_sum] at hsum_pair
    have hb1 := hidx_big r1
    have hb2 := hidx_big r2
    omega
  have hcard_fam : ∀ r : Fin 8, (fam r).card = F j (t - shentu (idx r)) := by
    intro r
    unfold fam F
    apply Finset.card_image_of_injOn
    intro u1 hu1 u2 hu2 heq
    have h1 := (hidx_range r).1
    have hbig := hidx_big r
    have hle := hidx_le r
    have hn1 : idx r - 1 ∉ u1 := by
      intro hm
      have ht1 := Finset.single_le_sum (f := fun i => shentu (i + 1))
        (fun _ _ => Nat.zero_le _) hm
      rw [show idx r - 1 + 1 = idx r by omega, (mem_subsetsWithSum.mp hu1).2] at ht1
      omega
    have hn2 : idx r - 1 ∉ u2 := by
      intro hm
      have ht2 := Finset.single_le_sum (f := fun i => shentu (i + 1))
        (fun _ _ => Nat.zero_le _) hm
      rw [show idx r - 1 + 1 = idx r by omega, (mem_subsetsWithSum.mp hu2).2] at ht2
      omega
    have hh := congrArg (fun x => x.erase (idx r - 1)) heq
    simpa [hn1, hn2] using hh
  calc
    ∑ r : Fin 8, F j (t - shentu (idx r))
        = ∑ r ∈ (Finset.univ : Finset (Fin 8)), (fam r).card := by
          apply Finset.sum_congr rfl; intro r _; exact (hcard_fam r).symm
    _ = (Finset.univ.biUnion fam).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (subsetsWithSum shentu j t).card := Finset.card_le_card hsub
    _ = F j t := rfl

private theorem step3_d {j : ℕ} (hj : 110 ≤ j)
    (hb_all : ∀ i, 111 ≤ i → i ≤ j + 1 → (shentu i : ℚ) ≤ qRat * (shentu (i - 1) : ℚ)) :
    ∀ t : ℕ, 105 ≤ t → (t : ℚ) ≤ H (j + 1) → (t : ℚ) ^ 2 / 2 ≤ (F (j + 1) t : ℚ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht1 ht2
    by_cases hsmall : t ≤ 20000
    · have hC2 : (t : ℚ) * (t : ℚ) ≤ 2 * (F 110 t : ℚ) := by
        exact_mod_cast computed_C2 ht1 hsmall
      have hmono : (F 110 t : ℚ) ≤ (F (j + 1) t : ℚ) := by
        exact_mod_cast F_mono_left (by omega : 110 ≤ j + 1)
      linarith
    · have ht_gt : 20000 < t := by omega
      have htq_gt : (20000 : ℚ) < (t : ℚ) := by exact_mod_cast ht_gt
      have hH_eq : (t : ℚ) ≤ (6 / 5 : ℚ) * (maxW (j + 1) : ℚ) := by
        unfold H at ht2
        rcases le_max_iff.mp ht2 with hle20 | hle65
        · linarith
        · exact hle65
      obtain ⟨h, hh_mem, hh_eq⟩ := exists_eq_maxW (show 1 ≤ j + 1 by omega)
      have hh1 := (Finset.mem_Icc.mp hh_mem).1
      have hh2 := (Finset.mem_Icc.mp hh_mem).2
      have hwh : (5 / 6 : ℚ) * (t : ℚ) ≤ (shentu h : ℚ) := by
        rw [hh_eq]; linarith
      have hh_gt_110 : 110 < h := by
        by_contra hle
        have h7139 : (shentu h : ℚ) ≤ 7139 := by
          exact_mod_cast computed_C0_max hh1 (by omega)
        linarith
      let S_low : Finset ℕ := (Finset.Icc 110 (h - 1)).filter (fun i => 2 * shentu i ≤ t)
      have h110_mem : 110 ∈ S_low := by
        rw [Finset.mem_filter, Finset.mem_Icc, computed_C0_w110]
        omega
      let p := S_low.max' ⟨110, h110_mem⟩
      have hp_mem : p ∈ S_low := Finset.max'_mem S_low ⟨110, h110_mem⟩
      have hp_range := Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1
      have hp_le_half : 2 * shentu p ≤ t := (Finset.mem_filter.mp hp_mem).2
      have hp_ge_110 : 110 ≤ p := hp_range.1
      have hp_lt_h : p < h := by omega
      have hwp_q : (shentu p : ℚ) ≤ (t : ℚ) / 2 := by
        have : (2 : ℚ) * (shentu p : ℚ) ≤ (t : ℚ) := by exact_mod_cast hp_le_half
        linarith
      have hpr_bound : ∀ r : ℕ, p + r ≤ j + 1 →
          (shentu (p + r) : ℚ) ≤ qRat ^ r * ((t : ℚ) / 2) := by
        intro r hpr
        have h1 := ratio_pow_bound hb_all hp_ge_110 r hpr
        have hq_nn : (0 : ℚ) ≤ qRat ^ r := by unfold qRat; positivity
        exact h1.trans (mul_le_mul_of_nonneg_left hwp_q hq_nn)
      have hp8_lt_h : p + 8 < h := by
        by_contra hle
        have hd : h - p ≤ 8 := by omega
        have hph : p + (h - p) = h := by omega
        have hb1 := hpr_bound (h - p) (by omega)
        rw [hph] at hb1
        have hq_ge1 : (1 : ℚ) ≤ qRat := by unfold qRat; norm_num
        have hpow_le : qRat ^ (h - p) ≤ qRat ^ 8 := pow_le_pow_right₀ hq_ge1 hd
        have hR1 := R1_bound
        nlinarith
      -- For r in Fin 8, idx r = p + r.val + 1 lies in [111, h - 1].
      let idx (r : Fin 8) : ℕ := p + r.val + 1
      have hidx_gt_half : ∀ r : Fin 8, t < 2 * shentu (idx r) := by
        intro r
        have hidx_def : idx r = p + r.val + 1 := rfl
        by_contra hle
        have hmem : idx r ∈ S_low := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        have hle_p : idx r ≤ p := Finset.le_max' S_low (idx r) hmem
        omega
      have hidx_ub : ∀ r : Fin 8, (shentu (idx r) : ℚ) ≤ qRat ^ (r.val + 1) * ((t : ℚ) / 2) := by
        intro r
        simpa [idx, Nat.add_assoc] using hpr_bound (r.val + 1) (by omega)
      have hidx_lt_56 : ∀ r : Fin 8, (shentu (idx r) : ℚ) < (5 / 6 : ℚ) * (t : ℚ) := by
        intro r
        have hq_ge1 : (1 : ℚ) ≤ qRat := by unfold qRat; norm_num
        have hpow_le : qRat ^ (r.val + 1) ≤ qRat ^ 8 := pow_le_pow_right₀ hq_ge1 (by omega)
        have h1 := hidx_ub r
        have hR1 := R1_bound
        nlinarith
      have hidx_le_t : ∀ r : Fin 8, shentu (idx r) ≤ t := by
        intro r
        have hlt := hidx_lt_56 r
        have : (shentu (idx r) : ℚ) ≤ (t : ℚ) := by linarith
        exact_mod_cast this
      have hmr_bounds : ∀ r : Fin 8,
          105 ≤ t - shentu (idx r) ∧ t - shentu (idx r) < t ∧
            (t : ℚ) * (1 - qRat ^ (r.val + 1) / 2) ≤ ((t - shentu (idx r) : ℕ) : ℚ) := by
        intro r
        have hlt56 := hidx_lt_56 r
        have hle_t := hidx_le_t r
        have hbig := hidx_gt_half r
        have hcast : ((t - shentu (idx r) : ℕ) : ℚ) = (t : ℚ) - (shentu (idx r) : ℚ) :=
          Nat.cast_sub hle_t
        have hge105_q : (105 : ℚ) ≤ ((t - shentu (idx r) : ℕ) : ℚ) := by
          rw [hcast]; linarith
        refine ⟨by exact_mod_cast hge105_q, by omega, ?_⟩
        rw [hcast]
        have hub := hidx_ub r
        linarith
      have hsum_F : (∑ r : Fin 8, (F (j + 1) (t - shentu (idx r)) : ℚ)) ≤ (F (j + 1) t : ℚ) := by
        exact_mod_cast F_ge_sum_large_shifts
          (idx := idx)
          (fun r1 r2 he => by ext; simp [idx] at he; omega)
          (fun r => by dsimp only [idx]; exact ⟨by omega, by omega⟩)
          hidx_gt_half
          hidx_le_t
      have hterm_lb : ∀ r : Fin 8,
          ((t : ℚ) ^ 2 / 2) * (1 - qRat ^ (r.val + 1) / 2) ^ 2 ≤
            (F (j + 1) (t - shentu (idx r)) : ℚ) := by
        intro r
        have hmb := hmr_bounds r
        have hih := ih (t - shentu (idx r)) hmb.2.1 hmb.1 (by
          have : ((t - shentu (idx r) : ℕ) : ℚ) ≤ (t : ℚ) := by
            exact_mod_cast (show t - shentu (idx r) ≤ t by omega)
          linarith)
        have h1m_pos : (0 : ℚ) ≤ 1 - qRat ^ (r.val + 1) / 2 := by
          have hq_ge1 : (1 : ℚ) ≤ qRat := by unfold qRat; norm_num
          have hpow_le : qRat ^ (r.val + 1) ≤ qRat ^ 8 := pow_le_pow_right₀ hq_ge1 (by omega)
          have hR1 := R1_bound
          linarith
        have hprod_nn : (0 : ℚ) ≤ (t : ℚ) * (1 - qRat ^ (r.val + 1) / 2) := by
          positivity
        have hsq : ((t : ℚ) * (1 - qRat ^ (r.val + 1) / 2)) ^ 2 ≤
            ((t - shentu (idx r) : ℕ) : ℚ) ^ 2 :=
          pow_le_pow_left₀ hprod_nn hmb.2.2 2
        have hsq_half : ((t : ℚ) ^ 2 / 2) * (1 - qRat ^ (r.val + 1) / 2) ^ 2 ≤
            ((t - shentu (idx r) : ℕ) : ℚ) ^ 2 / 2 := by
          rw [mul_pow] at hsq
          linarith
        exact hsq_half.trans hih
      have hS_gt1 : (1 : ℚ) < ∑ r : Fin 8, (1 - qRat ^ (r.val + 1) / 2) ^ 2 := R2_bound_fin
      have hsum_lb : ((t : ℚ) ^ 2 / 2) * (∑ r : Fin 8, (1 - qRat ^ (r.val + 1) / 2) ^ 2) ≤
          ∑ r : Fin 8, (F (j + 1) (t - shentu (idx r)) : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun r _ => hterm_lb r)
      have ht2_pos : (0 : ℚ) ≤ (t : ℚ) ^ 2 / 2 := by positivity
      calc
        (t : ℚ) ^ 2 / 2 = ((t : ℚ) ^ 2 / 2) * 1 := (mul_one _).symm
        _ ≤ ((t : ℚ) ^ 2 / 2) * (∑ r : Fin 8, (1 - qRat ^ (r.val + 1) / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hS_gt1.le ht2_pos
        _ ≤ ∑ r : Fin 8, (F (j + 1) (t - shentu (idx r)) : ℚ) := hsum_lb
        _ ≤ (F (j + 1) t : ℚ) := hsum_F

private theorem IndState_all (j : ℕ) (hj : 110 ≤ j) : IndState j := by
  induction j, hj using Nat.le_induction with
  | base => exact IndState_base
  | succ k hk ih =>
    have ⟨ha_next, hb_next⟩ := step1_ab hk ih
    have hc_next := step2_c hk ih ha_next hb_next
    have hb_all : ∀ i, 111 ≤ i → i ≤ k + 1 → (shentu i : ℚ) ≤ qRat * (shentu (i - 1) : ℚ) := by
      intro i hi1 hi2
      by_cases he : i = k + 1
      · subst he; simpa using hb_next
      · exact ih.2.1 i hi1 (by omega)
    have hd_next := step3_d hk hb_all
    refine ⟨?_, hb_all, hc_next, hd_next⟩
    intro i hi1 hi2
    by_cases he : i = k + 1
    · subst he; exact ha_next
    · exact ih.1 i hi1 (by omega)

-- Main theorems: Part 2 (565B) and Part 4 (565D).

private theorem shentu_gt_index (n : ℕ) (hn : 8 ≤ n) : n < shentu n := by
  by_cases hle : n ≤ 110
  · exact computed_C4_gt hn hle
  · have hI := (IndState_all n (by omega)).1 n (by omega) le_rfl
    have hnq : (111 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 111 ≤ n by omega)
    have : (n : ℚ) < (shentu n : ℚ) := by nlinarith
    exact_mod_cast this

private theorem shentu_ratio_ge_78 (k : ℕ) (hk : 78 ≤ k) :
    2 * shentu (k + 1) ^ 8 ≤ 3 * shentu k ^ 8 := by
  by_cases hle : k ≤ 104
  · exact computed_C5_ratio hk hle
  · let j := max 110 k
    have hj : 110 ≤ j := le_max_left _ _
    have hkj : k ≤ j := le_max_right _ _
    have hFjk : F j k = shentu k := by
      rw [F_eq_of_large_weights (show k - 1 ≤ j by omega) (fun i hi1 _ => by
        have hgt := shentu_gt_index i (by omega)
        omega)]
      exact (shentu_eq_F k (by omega)).symm
    have hFjk1 : F j (k + 1) = shentu (k + 1) := by
      rw [F_eq_of_large_weights hkj (fun i hi1 _ => by
        have hgt := shentu_gt_index i (by omega)
        omega)]
      exact (shentu_eq_F (k + 1) (by omega)).symm
    have hc := (IndState_all j hj).2.2.1 k (by omega)
    rw [hFjk, hFjk1] at hc
    have hU := U_lt_1051 j hj
    have hw_nn : (0 : ℚ) ≤ (shentu k : ℚ) := by positivity
    have hratio : (shentu (k + 1) : ℚ) ≤ (1051 / 1000 : ℚ) * (shentu k : ℚ) := by
      nlinarith
    have hpow : (shentu (k + 1) : ℚ) ^ 8 ≤ ((1051 / 1000 : ℚ) * (shentu k : ℚ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) hratio 8
    have hR4 := R4_bound
    have hpow_w : (0 : ℚ) ≤ (shentu k : ℚ) ^ 8 := by positivity
    have hq_ineq : (2 : ℚ) * (shentu (k + 1) : ℚ) ^ 8 ≤ 3 * (shentu k : ℚ) ^ 8 := by
      rw [mul_pow] at hpow
      nlinarith
    exact_mod_cast hq_ineq

-- Section 3: Superpolynomial growth via reserved-index completeness and odd-index bootstrap.

private theorem shentu_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ shentu n := by
  by_cases hle : n ≤ 110
  · have h : ∀ k : Fin 111, 1 ≤ k.val → 1 ≤ wKnown110 k.val := by decide
    rw [shentu_eq_wKnown110 hle]
    exact h ⟨n, by omega⟩ hn
  · have hgt := shentu_gt_index n (by omega)
    omega

private theorem shentu_sq_ge_105 {n : ℕ} (hn : 105 ≤ n) : n * n ≤ 2 * shentu n := by
  by_cases hle : n ≤ 110
  · exact computed_C4_sq hn hle
  · have hI := (IndState_all n (by omega)).1 n (by omega) le_rfl
    have hq : (n : ℚ) * (n : ℚ) ≤ 2 * (shentu n : ℚ) := by nlinarith
    exact_mod_cast hq

private theorem shentu_ratio_ge_111 {i : ℕ} (hi : 111 ≤ i) :
    (shentu i : ℚ) ≤ qRat * (shentu (i - 1) : ℚ) :=
  (IndState_all i (by omega)).2.1 i hi le_rfl

private theorem shentu_step2_le_double {i : ℕ} (hi : 110 ≤ i) :
    shentu (i + 2) ≤ 2 * shentu i := by
  have h1 := shentu_ratio_ge_111 (i := i + 1) (by omega)
  have h2 := shentu_ratio_ge_111 (i := i + 2) (by omega)
  have hs1 : i + 1 - 1 = i := by omega
  have hs2 : i + 2 - 1 = i + 1 := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hq_nn : (0 : ℚ) ≤ qRat := by unfold qRat; norm_num
  have hq2 : qRat * qRat ≤ 2 := by unfold qRat; norm_num
  have hw_nn : (0 : ℚ) ≤ (shentu i : ℚ) := by positivity
  have hcomb : (shentu (i + 2) : ℚ) ≤ 2 * (shentu i : ℚ) := by nlinarith
  exact_mod_cast hcomb

private def prefixSum110 : ℕ → ℕ
  | 0 => 0
  | m + 1 => prefixSum110 m + wKnown110 (m + 1)

private theorem sum_wKnown110_eq_prefixSum110 (m : ℕ) :
    ∑ k ∈ Finset.range m, wKnown110 (k + 1) = prefixSum110 m := by
  induction m with
  | zero => simp [prefixSum110]
  | succ m ih => rw [Finset.sum_range_succ, ih, prefixSum110]

private theorem wKnown110_complete_cert :
    ∀ m : Fin 110, wKnown110 (m.val + 1) ≤ prefixSum110 m.val + 1 := by
  decide +kernel

private def resIdx (m : ℕ) : ℕ :=
  if m < 110 then m + 1 else 110 + 2 * (m - 109)

private theorem resIdx_pos (m : ℕ) : 1 ≤ resIdx m := by
  unfold resIdx; split_ifs <;> omega

private theorem resIdx_strictMono : StrictMono resIdx := by
  intro a b hab
  unfold resIdx
  split_ifs <;> omega

private theorem resIdx_not_odd_gt110 (m : ℕ) :
    resIdx m ≤ 110 ∨ resIdx m % 2 = 0 := by
  unfold resIdx; split_ifs <;> omega

private def resSum (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, shentu (resIdx k)

private theorem resSum_lt110 {m : ℕ} (hm : m ≤ 110) :
    resSum m = prefixSum110 m := by
  unfold resSum
  rw [← sum_wKnown110_eq_prefixSum110]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k < m := Finset.mem_range.mp hk
  have hr : resIdx k = k + 1 := by unfold resIdx; rw [ite_eq_left (by omega)]
  rw [hr, shentu_eq_wKnown110 (by omega)]

private theorem resSum_110 : resSum 110 = 171383 := by
  rw [resSum_lt110 le_rfl]
  decide

private theorem res_weight_le_resSum_ge110 {m : ℕ} (hm : 110 ≤ m) :
    shentu (resIdx m) ≤ resSum m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hr : resIdx 110 = 112 := by unfold resIdx; simp
    rw [hr, resSum_110]
    have hstep : shentu 112 ≤ 2 * shentu 110 := shentu_step2_le_double (i := 110) le_rfl
    rw [computed_C0_w110] at hstep
    omega
  | succ k hk ih =>
    have hrm : resIdx (k + 1) = resIdx k + 2 := by
      unfold resIdx
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    have hrge : 110 ≤ resIdx k := by
      unfold resIdx; rw [ite_eq_right (by omega)]; omega
    have hstep := shentu_step2_le_double hrge
    rw [hrm]
    have hsum : resSum (k + 1) = resSum k + shentu (resIdx k) := by
      unfold resSum; rw [Finset.sum_range_succ]
    omega

private theorem res_weight_le_succ_resSum (m : ℕ) :
    shentu (resIdx m) ≤ resSum m + 1 := by
  by_cases h : m < 110
  · have hr : resIdx m = m + 1 := by unfold resIdx; rw [ite_eq_left h]
    rw [hr, shentu_eq_wKnown110 (by omega), resSum_lt110 (by omega)]
    exact wKnown110_complete_cert ⟨m, h⟩
  · have hle := res_weight_le_resSum_ge110 (m := m) (by omega)
    omega

private theorem res_complete (m : ℕ) :
    ∀ t ≤ resSum m, ∃ S ⊆ Finset.range m, ∑ k ∈ S, shentu (resIdx k) = t := by
  induction m with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by simp [resSum] at ht; omega
    subst ht0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ m ih =>
    intro t ht
    have hsum : resSum (m + 1) = resSum m + shentu (resIdx m) := by
      unfold resSum; rw [Finset.sum_range_succ]
    by_cases hle : t ≤ resSum m
    · obtain ⟨S, hS, hSt⟩ := ih t hle
      exact ⟨S, hS.trans (Finset.range_mono (Nat.le_succ m)), hSt⟩
    · have hw := res_weight_le_succ_resSum m
      have hwt : shentu (resIdx m) ≤ t := by omega
      have hrem : t - shentu (resIdx m) ≤ resSum m := by omega
      obtain ⟨S, hS, hSt⟩ := ih (t - shentu (resIdx m)) hrem
      refine ⟨insert m S, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
        · exact Finset.range_mono (Nat.le_succ m) (hS hx)
      · have hm_not : m ∉ S := fun hm => by
          have := Finset.mem_range.mp (hS hm); omega
        rw [Finset.sum_insert hm_not, hSt]
        omega

private theorem resSum_ge (m : ℕ) : m ≤ resSum m := by
  induction m with
  | zero => simp [resSum]
  | succ m ih =>
    have hsum : resSum (m + 1) = resSum m + shentu (resIdx m) := by
      unfold resSum; rw [Finset.sum_range_succ]
    have hp := shentu_pos (resIdx_pos m)
    omega

private theorem res_represents_zero_based (t : ℕ) :
    ∃ R : Finset ℕ, (∀ x ∈ R, x + 1 ≤ 110 ∨ (x + 1) % 2 = 0) ∧
      ∑ x ∈ R, shentu (x + 1) = t := by
  classical
  obtain ⟨S, _, hSt⟩ := res_complete t t (resSum_ge t)
  refine ⟨S.image (fun k => resIdx k - 1), ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have hp := resIdx_pos k
    have hsub : resIdx k - 1 + 1 = resIdx k := by omega
    rw [hsub]
    exact resIdx_not_odd_gt110 k
  · rw [Finset.sum_image]
    · rw [← hSt]
      apply Finset.sum_congr rfl
      intro k _
      have hp := resIdx_pos k
      rw [show resIdx k - 1 + 1 = resIdx k by omega]
    · intro a _ b _ hab
      dsimp only at hab
      have ha := resIdx_pos a
      have hb := resIdx_pos b
      exact resIdx_strictMono.injective (by omega)

private theorem shentu_ge_pow_free_odd {h n : ℕ} (hh : 110 ≤ h) (hn : 8 ≤ n)
    (hSh : totalWeight h ≤ n) :
    2 ^ ((h - 110) / 2) ≤ shentu n := by
  classical
  let k := (h - 110) / 2
  let oddImg (A : Finset ℕ) : Finset ℕ := A.image (fun r => 110 + 2 * r)
  have hO_sub : ∀ A ∈ (Finset.range k).powerset, oddImg A ⊆ Finset.range h := by
    intro A hA x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hrk : r < k := Finset.mem_range.mp (Finset.mem_powerset.mp hA hr)
    exact Finset.mem_range.mpr (by omega)
  have hO_sum_le : ∀ A ∈ (Finset.range k).powerset, ∑ x ∈ oddImg A, shentu (x + 1) ≤ n := by
    intro A hA
    have hle : ∑ x ∈ oddImg A, shentu (x + 1) ≤ totalWeight h :=
      Finset.sum_le_sum_of_subset (hO_sub A hA)
    omega
  let resPart (A : Finset ℕ) : Finset ℕ :=
    Classical.choose (res_represents_zero_based (n - ∑ x ∈ oddImg A, shentu (x + 1)))
  have hR_prop : ∀ A, ∀ x ∈ resPart A, x + 1 ≤ 110 ∨ (x + 1) % 2 = 0 :=
    fun A => (Classical.choose_spec (res_represents_zero_based (n - ∑ x ∈ oddImg A, shentu (x + 1)))).1
  have hR_sum : ∀ A, ∑ x ∈ resPart A, shentu (x + 1) = n - ∑ x ∈ oddImg A, shentu (x + 1) :=
    fun A => (Classical.choose_spec (res_represents_zero_based (n - ∑ x ∈ oddImg A, shentu (x + 1)))).2
  let phi (A : Finset ℕ) : Finset ℕ := oddImg A ∪ resPart A
  have hdisj : ∀ A, Disjoint (oddImg A) (resPart A) := by
    intro A
    rw [Finset.disjoint_left]
    intro x hxO hxR
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxO
    have hnot := hR_prop A (110 + 2 * r) hxR
    omega
  have hphi_mem : ∀ A ∈ (Finset.range k).powerset, phi A ∈ subsetsWithSum shentu (n - 1) n := by
    intro A hA
    rw [mem_subsetsWithSum]
    have hsum_phi : ∑ x ∈ phi A, shentu (x + 1) = n := by
      unfold phi
      rw [Finset.sum_union (hdisj A), hR_sum A]
      have hle := hO_sum_le A hA
      omega
    refine ⟨?_, hsum_phi⟩
    intro x hx
    have hterm : shentu (x + 1) ≤ n := by
      have hle := Finset.single_le_sum (f := fun i => shentu (i + 1)) (fun _ _ => Nat.zero_le _) hx
      omega
    have hxlt : x < n - 1 := by
      by_contra hge
      have hgt := shentu_gt_index (x + 1) (by omega)
      omega
    exact Finset.mem_range.mpr hxlt
  have hphi_inj : Set.InjOn phi ↑((Finset.range k).powerset) := by
    intro A1 _ A2 _ heq
    have hfilter : ∀ A, (phi A).filter (fun x => 110 < x + 1 ∧ (x + 1) % 2 = 1) = oddImg A := by
      intro A
      ext x
      simp only [Finset.mem_filter, phi, Finset.mem_union]
      constructor
      · rintro ⟨hxO | hxR, h1, h2⟩
        · exact hxO
        · have hnot := hR_prop A x hxR; omega
      · intro hxO
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxO
        exact ⟨Or.inl (Finset.mem_image.mpr ⟨r, hr, rfl⟩), by omega, by omega⟩
    have hOeq : oddImg A1 = oddImg A2 := by
      rw [← hfilter A1, ← hfilter A2, heq]
    ext r
    constructor
    · intro hr1
      have hmem : 110 + 2 * r ∈ oddImg A2 := by
        rw [← hOeq]; exact Finset.mem_image.mpr ⟨r, hr1, rfl⟩
      obtain ⟨r2, hr2, he⟩ := Finset.mem_image.mp hmem
      have : r2 = r := by omega
      rwa [← this]
    · intro hr2
      have hmem : 110 + 2 * r ∈ oddImg A1 := by
        rw [hOeq]; exact Finset.mem_image.mpr ⟨r, hr2, rfl⟩
      obtain ⟨r1, hr1, he⟩ := Finset.mem_image.mp hmem
      have : r1 = r := by omega
      rwa [← this]
  have hcard := Finset.card_le_card_of_injOn phi hphi_mem hphi_inj
  rw [Finset.card_powerset, Finset.card_range] at hcard
  rw [shentu_eq_F n (by omega)]
  exact hcard

private theorem shentu_le_pow_sqrt (k : ℕ) (hk : 1 ≤ k) :
    shentu k ≤ 2 ^ (105 + Nat.sqrt (2 * k)) := by
  by_cases hk3 : k ≤ 3
  · rw [shentu_seed hk3]
    have h1 : 3 ≤ 2 ^ 105 := by decide
    have h2 : 2 ^ 105 ≤ 2 ^ (105 + Nat.sqrt (2 * k)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [shentu_eq_F k (by omega)]
    unfold F
    have hsub : subsetsWithSum shentu (k - 1) k ⊆
        (Finset.range (105 + Nat.sqrt (2 * k))).powerset := by
      intro s hs
      obtain ⟨_, hsum⟩ := mem_subsetsWithSum.mp hs
      rw [Finset.mem_powerset]
      intro j hj
      have hterm : shentu (j + 1) ≤ k := by
        have hle := Finset.single_le_sum (f := fun i => shentu (i + 1)) (fun _ _ => Nat.zero_le _) hj
        omega
      rw [Finset.mem_range]
      by_cases hj105 : j + 1 < 105
      · omega
      · have hsq := shentu_sq_ge_105 (n := j + 1) (by omega)
        have hle_sqrt : j + 1 ≤ Nat.sqrt (2 * k) := Nat.le_sqrt.mpr (by omega)
        omega
    have hcard := Finset.card_le_card hsub
    simpa [Finset.card_powerset, Finset.card_range] using hcard

private theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega

private theorem shentu_superpoly_nat (D M : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → M * n ^ D < shentu n := by
  let L0 := max 500 (32 * (D + 1) + 2 * M + 400)
  refine ⟨2 ^ L0, Nat.one_le_pow _ _ (by omega), ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn
  let L := Nat.log 2 n
  have hL_ge : L0 ≤ L := Nat.le_log_of_pow_le (by omega) hn
  have hL_ge_500 : 500 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_ge_param : 32 * (D + 1) + 2 * M + 400 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hpow_le_n : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) n
  let u := L / 2
  have hu_ge_250 : 250 ≤ u := by omega
  have hu_ge_param : 16 * (D + 1) + M + 200 ≤ u := by omega
  let h := u * u / 2
  have hh_ge_110 : 110 ≤ h := by
    have : 250 * 250 ≤ u * u := Nat.mul_le_mul hu_ge_250 hu_ge_250
    omega
  have hSh_le_n : totalWeight h ≤ n := by
    have hterm_le : ∀ i ∈ Finset.range h, shentu (i + 1) ≤ 2 ^ (105 + u) := by
      intro i hi
      have hih : i + 1 ≤ h := by have := Finset.mem_range.mp hi; omega
      have h2k : 2 * (i + 1) ≤ u * u := by omega
      have hsqrt : Nat.sqrt (2 * (i + 1)) ≤ u :=
        (Nat.sqrt_le_sqrt h2k).trans_eq (Nat.sqrt_eq u)
      exact (shentu_le_pow_sqrt (i + 1) (by omega)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hsum_le : totalWeight h ≤ h * 2 ^ (105 + u) := by
      unfold totalWeight
      calc
        ∑ i ∈ Finset.range h, shentu (i + 1)
            ≤ ∑ _i ∈ Finset.range h, 2 ^ (105 + u) := Finset.sum_le_sum hterm_le
        _ = h * 2 ^ (105 + u) := by simp
    let v := u - 107
    have hv_ge4 : 4 ≤ v := by omega
    have hu_le_2v : u ≤ 2 * v := by omega
    have hh_le_pow : h ≤ 2 ^ (u - 105) := by
      have h1 : u * u ≤ (2 * v) * (2 * v) := Nat.mul_le_mul hu_le_2v hu_le_2v
      have h1b : (2 * v) * (2 * v) = 4 * (v * v) := by ring
      have h2 : h ≤ 2 * (v * v) := by omega
      have h3 : v * v ≤ 2 ^ v := sq_le_two_pow hv_ge4
      have h4 : 2 * 2 ^ v = 2 ^ (v + 1) := by rw [pow_succ, mul_comm]
      have h5 : 2 ^ (v + 1) ≤ 2 ^ (u - 105) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc
      totalWeight h ≤ h * 2 ^ (105 + u) := hsum_le
      _ ≤ 2 ^ (u - 105) * 2 ^ (105 + u) := Nat.mul_le_mul_right _ hh_le_pow
      _ = 2 ^ ((u - 105) + (105 + u)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n := hpow_le_n
  have hn_ge8 : 8 ≤ n := by
    have : 8 ≤ 2 ^ L := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hshentu_lb : 2 ^ ((h - 110) / 2) ≤ shentu n :=
    shentu_ge_pow_free_odd hh_ge_110 hn_ge8 hSh_le_n
  have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
  have hnD_le : n ^ D ≤ 2 ^ ((L + 1) * D) := by
    calc
      n ^ D ≤ (2 ^ (L + 1)) ^ D := Nat.pow_le_pow_left hn_lt_pow.le D
      _ = 2 ^ ((L + 1) * D) := (pow_mul 2 (L + 1) D).symm
  have hprod_lt : M * n ^ D < 2 ^ (M + (L + 1) * D) := by
    have hpos : 0 < 2 ^ ((L + 1) * D) := Nat.pos_of_ne_zero (by positivity)
    calc
      M * n ^ D ≤ M * 2 ^ ((L + 1) * D) := Nat.mul_le_mul_left M hnD_le
      _ < 2 ^ M * 2 ^ ((L + 1) * D) := Nat.mul_lt_mul_of_pos_right hM_lt hpos
      _ = 2 ^ (M + (L + 1) * D) := (pow_add 2 _ _).symm
  have hexp_le : M + (L + 1) * D ≤ (h - 110) / 2 := by
    have huu : u * (16 * (D + 1) + M + 200) ≤ u * u := Nat.mul_le_mul_left u hu_ge_param
    have hL1 : L + 1 ≤ 4 * u := by omega
    have hLD : (L + 1) * D ≤ 4 * u * D := Nat.mul_le_mul_right D hL1
    have h4uM : 4 * M ≤ u * M := Nat.mul_le_mul_right M (by omega)
    have hbound : 4 * (M + (L + 1) * D) + 230 ≤ u * u := by
      have : 4 * (M + (L + 1) * D) + 230 ≤ u * (16 * (D + 1) + M + 200) := by
        nlinarith
      exact this.trans huu
    omega
  exact lt_of_lt_of_le hprod_lt ((Nat.pow_le_pow_right (by omega) hexp_le).trans hshentu_lb)

theorem wishpool_solution : wishpool_target_prop := by
  intro d _hd B
  let D : ℕ := Nat.ceil d
  let M : ℕ := max 1 (Nat.ceil B)
  obtain ⟨N, hN1, hN⟩ := shentu_superpoly_nat D M
  refine ⟨N, hN1, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hd_le : d ≤ (D : ℝ) := Nat.le_ceil d
  have hB_le : B ≤ (M : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 (Nat.ceil B))
  have hpow_le : (n : ℝ) ^ d ≤ (n : ℝ) ^ D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hd_le
  have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hnat_lt : ((M * n ^ D : ℕ) : ℝ) < (shentu n : ℝ) := by
    exact_mod_cast hN n hn
  push_cast at hnat_lt
  calc
    B * (n : ℝ) ^ d ≤ (M : ℝ) * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right hB_le hpow_nn
    _ ≤ (M : ℝ) * (n : ℝ) ^ D := mul_le_mul_of_nonneg_left hpow_le hM_nn
    _ < (shentu n : ℝ) := hnat_lt
