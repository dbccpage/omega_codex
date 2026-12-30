import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Defs

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section

section Signs
variable {t : ℕ}

theorem ksg_erase_of_lt (B : Finset (Fin t)) {i j : Fin t} (hi : i ∈ B) (hij : i < j) :
    koszulSign₂ t (B.erase i) j = -koszulSign₂ t B j := by
  unfold koszulSign₂
  have h2 : i ∈ B.filter (· < j) := Finset.mem_filter.2 ⟨hi, hij⟩
  rw [Finset.filter_erase, Finset.card_erase_of_mem h2]
  obtain ⟨n, hn⟩ : ∃ n, (B.filter (· < j)).card = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨i, h2⟩)).symm⟩
  rw [hn, Nat.add_sub_cancel, pow_succ]
  ring

theorem ksg_erase_of_not_lt (B : Finset (Fin t)) {i j : Fin t} (hij : ¬ i < j) :
    koszulSign₂ t (B.erase i) j = koszulSign₂ t B j := by
  unfold koszulSign₂
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [hij]

end Signs

section Kop
variable {A : Type} [CommRing A] {t : ℕ}

theorem koszulOp_koszulOp_self_eq_zero (i : Fin t) (u : Finset (Fin t) → A) : koszulWedgeOperator t i (koszulWedgeOperator t i u) = 0 := by
  funext B
  simp [koszulWedgeOperator, Finset.mem_erase]

theorem koszulOp_anticomm (i j : Fin t) (u : Finset (Fin t) → A) :
    koszulWedgeOperator t i (koszulWedgeOperator t j u) = -koszulWedgeOperator t j (koszulWedgeOperator t i u) := by
  by_cases hij : i = j
  · subst hij; rw [koszulOp_koszulOp_self_eq_zero, neg_zero]
  funext B
  simp only [koszulWedgeOperator, Pi.neg_apply]
  by_cases hi : i ∈ B
  · by_cases hj : j ∈ B
    · have h1 : j ∈ B.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
      have h2 : i ∈ B.erase j := Finset.mem_erase.2 ⟨hij, hi⟩
      rw [if_pos hi, if_pos h1, if_pos hj, if_pos h2, Finset.erase_right_comm]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [ksg_erase_of_lt B hi h, ksg_erase_of_not_lt B (not_lt.2 h.le)]
        push_cast; ring
      · rw [ksg_erase_of_lt B hj h, ksg_erase_of_not_lt B (not_lt.2 h.le)]
        push_cast; ring
    · simp [hi, hj, Finset.mem_erase]
  · simp [hi, Finset.mem_erase]

variable (A) in
def koszulOpLinear (t : ℕ) (i : Fin t) : Module.End A (Finset (Fin t) → A) where
  toFun := koszulWedgeOperator t i
  map_add' u v := by
    funext B; simp only [koszulWedgeOperator, Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    funext B; simp only [koszulWedgeOperator, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem koszulOpLinear_apply (i : Fin t) (u : Finset (Fin t) → A) :
    koszulOpLinear A t i u = koszulWedgeOperator t i u := rfl

theorem koszulOpLinear_anti (i j : Fin t) :
    koszulOpLinear A t i * koszulOpLinear A t j = -(koszulOpLinear A t j * koszulOpLinear A t i) :=
  LinearMap.ext fun u => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, koszulOpLinear_apply]
    exact koszulOp_anticomm i j u

theorem koszulOpLinear_sq (i : Fin t) : koszulOpLinear A t i * koszulOpLinear A t i = 0 :=
  LinearMap.ext fun u => by
    simp only [Module.End.mul_apply, LinearMap.zero_apply, koszulOpLinear_apply]
    exact koszulOp_koszulOp_self_eq_zero i u

theorem map_koszulOp_apply {A' : Type} {F : Type*} [CommRing A'] [FunLike F A A'] [RingHomClass F A A'] (ψ : F) (i : Fin t)
    (u : Finset (Fin t) → A) (B : Finset (Fin t)) :
    ψ (koszulWedgeOperator t i u B) = koszulWedgeOperator t i (fun C => ψ (u C)) B := by
  simp only [koszulWedgeOperator]
  split_ifs <;> simp

def supportedOnCard (n : ℕ) (u : Finset (Fin t) → A) : Prop :=
  ∀ B : Finset (Fin t), B.card ≠ n → u B = 0

theorem supportedOnCard_koszulOp {n : ℕ} {u : Finset (Fin t) → A} (hu : supportedOnCard n u) (i : Fin t) :
    supportedOnCard (n + 1) (koszulWedgeOperator t i u) := by
  intro B hB
  simp only [koszulWedgeOperator]
  split_ifs with hi
  · have h1 := Finset.card_pos.2 ⟨i, hi⟩
    rw [hu (B.erase i) (by rw [Finset.card_erase_of_mem hi]; omega), mul_zero]
  · rfl

theorem hasCard_comb {n : ℕ} {u : Finset (Fin t) → A} (hu : supportedOnCard n u)
    (c : Fin t → A) : supportedOnCard (n + 1) ((∑ j, c j • koszulOpLinear A t j) u) := by
  intro B hB
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    koszulOpLinear_apply, supportedOnCard_koszulOp hu _ B hB, smul_zero, Finset.sum_const_zero]

theorem hasCard_prod {ι : Type*} (b : ι → Module.End A (Finset (Fin t) → A))
    (hb : ∀ i n u, supportedOnCard n u → supportedOnCard (n + 1) (b i u)) :
    ∀ (l : List ι) (n : ℕ) (u : Finset (Fin t) → A), supportedOnCard n u →
      supportedOnCard (n + l.length) ((l.map b).prod u)
  | [], n, u, h => by simpa using h
  | a :: l, n, u, h => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons, ← add_assoc]
    exact hb a _ _ (hasCard_prod b hb l n u h)

end Kop

section Map
variable {R S X Y : Type*} [CommRing R] [CommRing S] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module S Y] {ι : Type*}

theorem map_list_prod_end_apply (F : X → Y) (b : ι → Module.End R X) (b' : ι → Module.End S Y)
    (h : ∀ i u, F (b i u) = b' i (F u)) :
    ∀ (l : List ι) (u : X), F ((l.map b).prod u) = (l.map b').prod (F u)
  | [], u => by simp
  | a :: l, u => by
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, map_list_prod_end_apply F b b' h l u, h]

end Map

section Ring
variable {S M : Type*} [CommRing S] [Ring M] [Algebra S M] {ι : Type*}

theorem comb_anti (x : ι → M) (hx : ∀ l m, x l * x m = -(x m * x l)) (s : Finset ι)
    (c d : ι → S) :
    (∑ l ∈ s, c l • x l) * (∑ m ∈ s, d m • x m) =
      -((∑ m ∈ s, d m • x m) * (∑ l ∈ s, c l • x l)) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, hx, smul_neg, mul_comm (c l)]

theorem comb_sq [DecidableEq ι] (x : ι → M) (hx : ∀ l m, x l * x m = -(x m * x l))
    (hx2 : ∀ l, x l * x l = 0) (c : ι → S) (s : Finset ι) :
    (∑ l ∈ s, c l • x l) * (∑ l ∈ s, c l • x l) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : x a * (∑ l ∈ s, c l • x l) + (∑ l ∈ s, c l • x l) * x a = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hx, neg_add_cancel, smul_zero]
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, hx2, smul_zero, zero_add, ih, add_zero,
      smul_mul_assoc, mul_smul_comm, ← smul_add, h1, smul_zero]

end Ring

section Pr
variable {M : Type*} [Ring M]

theorem mul_prod_map_eq_smul_orderedInsert {ι : Type*} [LinearOrder ι] (b : ι → M)
    (hb : ∀ i j, b i * b j = -(b j * b i)) (hb2 : ∀ i, b i * b i = 0) (i : ι) :
    ∀ l : List ι, l.Pairwise (· < ·) →
      b i * (l.map b).prod = if i ∈ l then 0 else
        (-1 : ℤ) ^ (l.filter (fun x => decide (x < i))).length •
          ((l.orderedInsert (· ≤ ·) i).map b).prod
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := mul_prod_map_eq_smul_orderedInsert b hb hb2 i l hl.2
    rcases lt_trichotomy i a with h | h | h
    · have hni : i ∉ a :: l := by
        simp only [List.mem_cons, not_or]
        exact ⟨h.ne, fun hm => lt_asymm h (hl.1 i hm)⟩
      have hf : (a :: l).filter (fun x => decide (x < i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h.le
        · exact (h.trans (hl.1 x hx)).le
      rw [if_neg hni, hf, List.orderedInsert_cons, if_pos h.le]
      simp
    · subst h
      rw [if_pos (by simp), List.map_cons, List.prod_cons, ← mul_assoc, hb2, zero_mul]
    · have hmem : i ∈ a :: l ↔ i ∈ l := by
        simp only [List.mem_cons, h.ne', false_or]
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hb, neg_mul, mul_assoc, ih]
      by_cases hil : i ∈ l
      · rw [if_pos hil, if_pos (hmem.2 hil), mul_zero, neg_zero]
      · rw [if_neg hil, if_neg (mt hmem.1 hil), List.filter_cons, if_pos (by simpa using h),
          List.length_cons, List.orderedInsert_cons, if_neg (not_le.2 h), List.map_cons,
          List.prod_cons, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

variable {t : ℕ}

def sortedSubsetProd (b : Fin t → M) (A : Finset (Fin t)) : M := ((A.sort (· ≤ ·)).map b).prod

theorem sort_lt (A : Finset (Fin t)) : (A.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort (s := A) (r := (· ≤ ·))).and (Finset.sort_nodup (s := A) (r := (· ≤ ·)))).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem sort_insert_eq_orderedInsert (A : Finset (Fin t)) {i : Fin t} (hi : i ∉ A) :
    (insert i A).sort (· ≤ ·) = (A.sort (· ≤ ·)).orderedInsert (· ≤ ·) i := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort (s := insert i A) (r := (· ≤ ·)))
    (List.Pairwise.orderedInsert i _ (Finset.pairwise_sort (s := A) (r := (· ≤ ·))))
  refine List.Perm.trans ?_ (List.perm_orderedInsert (r := (· ≤ ·)) i _).symm
  rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.insert_val_of_notMem hi, ← Multiset.cons_coe,
    Finset.sort_eq]

theorem card_filter_lt_eq_length_filter_sort (A : Finset (Fin t)) (i : Fin t) :
    (A.filter (· < i)).card = ((A.sort (· ≤ ·)).filter (fun x => decide (x < i))).length := by
  rw [Finset.card_def, Finset.filter_val, ← Finset.sort_eq (s := A) (r := (· ≤ ·)),
    Multiset.filter_coe, Multiset.coe_card]

theorem mul_orderedProd_eq_smul_insert (b : Fin t → M) (hb : ∀ i j, b i * b j = -(b j * b i))
    (hb2 : ∀ i, b i * b i = 0) (A : Finset (Fin t)) (i : Fin t) :
    b i * sortedSubsetProd b A = if i ∈ A then 0 else koszulSign₂ t (insert i A) i • sortedSubsetProd b (insert i A) := by
  unfold sortedSubsetProd
  rw [mul_prod_map_eq_smul_orderedInsert b hb hb2 i _ (sort_lt A)]
  by_cases hi : i ∈ A
  · rw [if_pos ((Finset.mem_sort _).2 hi), if_pos hi]
  · rw [if_neg (mt (Finset.mem_sort _).1 hi), if_neg hi, sort_insert_eq_orderedInsert A hi, koszulSign₂,
      Finset.filter_insert, if_neg (lt_irrefl i), card_filter_lt_eq_length_filter_sort]

theorem orderedProd_empty (b : Fin t → M) : sortedSubsetProd b ∅ = 1 := by
  simp [sortedSubsetProd]

end Pr

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
