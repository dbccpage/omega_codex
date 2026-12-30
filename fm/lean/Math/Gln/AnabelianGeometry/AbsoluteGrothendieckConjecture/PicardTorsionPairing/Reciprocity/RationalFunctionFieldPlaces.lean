import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionValues

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem prod_zpow_eq_zpow_sum₃ {K ι : Type} [Field K] {c : K} (hc : c ≠ 0) (S : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ S, c ^ n i = c ^ ∑ i ∈ S, n i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hc, ih]

theorem ord_prod_zpow {ι : Type} (V : Place k F) (S : Finset ι) (f : ι → F) (n : ι → ℤ) (h : ∀ i : ι, f i ≠ 0) :
    ord V (∏ i ∈ S, f i ^ n i) = ∑ i ∈ S, n i * ord V (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ord_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ord_mul V (zpow_ne_zero _ (h a))
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h i)), ord_zpow, ih]

theorem val_prod_zpow {ι : Type} (V : Place k F) (S : Finset ι) (f : ι → F) (n : ι → ℤ) (h : ∀ i : ι, f i ≠ 0)
    (h0 : ∀ i ∈ S, ord V (f i) = 0) : val V (∏ i ∈ S, f i ^ n i) = ∏ i ∈ S, val V (f i) ^ n i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [val_one]
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, ord V (f i) = 0 := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h2 := h0 a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, val_mul V (by rw [ord_zpow, h2, mul_zero])
      (by rw [ord_prod_zpow V s f n h]; exact Finset.sum_nonneg fun i hi => by rw [h1 i hi, mul_zero]),
      val_zpow V (h a) h2, ih h1]

theorem eq_single_of_nonneg_of_deg_eq_one {D : Dv k F} (h0 : ∀ V : Place k F, 0 ≤ D V) (h1 : deg D = 1) :
    ∃ Q : Place k F, D = Finsupp.single Q 1 := by
  classical
  have hne : D ≠ 0 := fun h => by rw [h, deg_zero] at h1; exact zero_ne_one h1
  obtain ⟨Q, hQ⟩ := Finsupp.ne_iff.1 hne
  refine ⟨Q, (eq_of_le_of_deg (Finsupp.le_def.2 fun V => ?_) (by rw [h1, deg_single])).symm⟩
  rw [Finsupp.single_apply]
  have h2 := h0 V
  split_ifs with h
  · subst h
    have : D Q ≠ 0 := hQ
    omega
  · exact h2

theorem exists_poleDivisor_eq_single {t u : F} (ht : Transcendental k t) (hT : k⟮t⟯ = ⊤) (hu : t ∈ k⟮u⟯) :
    ∃ Q : Place k F, poleDivisor₇ k u = Finsupp.single Q 1 := by
  have hU : k⟮u⟯ = ⊤ := top_le_iff.1 (hT ▸ IntermediateField.adjoin_simple_le_iff.2 hu)
  have hu' : Transcendental k u := fun h => by
    obtain ⟨c, rfl⟩ := const_of_algebraic h
    rw [IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ c),
      IntermediateField.mem_bot] at hu
    obtain ⟨d, rfl⟩ := hu
    exact ht (isAlgebraic_algebraMap d)
  have h := (finrank_eq_deg_poleDivisor₂ hu').2
  rw [hU, IntermediateField.finrank_top] at h
  exact eq_single_of_nonneg_of_deg_eq_one (poleDivisor_apply_nonneg₂ u) (by rw [← h]; rfl)

open Classical in
theorem exists_places_ord_sub_algebraMap {t : F} (ht : Transcendental k t) (hT : k⟮t⟯ = ⊤) : ∃ (I : Place k F) (P : k → Place k F),
    (∀ c : k, P c ≠ I) ∧ (∀ c : k, t - algebraMap k F c ≠ 0) ∧ ∀ (c : k) (V : Place k F),
      ord V (t - algebraMap k F c) = (if P c = V then 1 else 0) - if I = V then 1 else 0 := by
  have h0 : ∀ c : k, t - algebraMap k F c ≠ 0 := fun c h =>
    ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap c)
  obtain ⟨I, hI⟩ := exists_poleDivisor_eq_single ht hT (IntermediateField.mem_adjoin_simple_self k t)
  have hP : ∀ c : k, ∃ Q : Place k F, poleDivisor₇ k (t - algebraMap k F c)⁻¹ = Finsupp.single Q 1 := fun c => by
    refine exists_poleDivisor_eq_single ht hT ?_
    have h1 := add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self k (t - algebraMap k F c)⁻¹))
      (IntermediateField.algebraMap_mem _ c)
    rwa [inv_inv, sub_add_cancel] at h1
  have hQ : ∀ c : k, ∃ Q : Place k F, poleDivisor₇ k (t - algebraMap k F c) = Finsupp.single Q 1 := fun c => by
    refine exists_poleDivisor_eq_single ht hT ?_
    have h1 := add_mem (IntermediateField.mem_adjoin_simple_self k (t - algebraMap k F c))
      (IntermediateField.algebraMap_mem _ c)
    rwa [sub_add_cancel] at h1
  choose P hP using hP
  have hc : ∀ c : k, poleDivisor₇ k (t - algebraMap k F c) = Finsupp.single I 1 := fun c => by
    obtain ⟨Q, hQ⟩ := hQ c
    rw [hQ]
    by_contra hne
    have hne : Q ≠ I := fun h => hne (by rw [h])
    have h1 := DFunLike.congr_fun hQ I
    have h2 := DFunLike.congr_fun hI I
    rw [poleDivisor_apply₅, Finsupp.single_apply, if_neg hne] at h1
    rw [poleDivisor_apply₅, Finsupp.single_eq_same] at h2
    have h3 : t - algebraMap k F c ∈ I.1 := (mem_iff_ord _ _).2 (by omega)
    have h4 := add_mem h3 (I.2.1 c)
    rw [sub_add_cancel, mem_iff_ord] at h4
    omega
  have key : ∀ (c : k) (V : Place k F), max 0 (ord V (t - algebraMap k F c)) = (if P c = V then 1 else 0) ∧
      max 0 (-ord V (t - algebraMap k F c)) = if I = V then 1 else 0 := fun c V => by
    have h1 := DFunLike.congr_fun (hP c) V
    have h2 := DFunLike.congr_fun (hc c) V
    rw [poleDivisor_apply₅, Finsupp.single_apply, ord_inv, neg_neg] at h1
    rw [poleDivisor_apply₅, Finsupp.single_apply] at h2
    exact ⟨h1, h2⟩
  refine ⟨I, P, fun c h => ?_, h0, fun c V => ?_⟩
  · obtain ⟨h1, h2⟩ := key c I
    rw [if_pos h] at h1
    rw [if_pos rfl] at h2
    omega
  · obtain ⟨h1, h2⟩ := key c V
    rw [← h1, ← h2]; omega

end
end AbsoluteGrothendieck.PicTorsionPairing
