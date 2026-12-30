import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Norm.Orders

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ps_pole (V : Place k F) : ∃ f : F, ord V f < 0 ∧ ∀ W : Place k F, W ≠ V → 0 ≤ ord W f := by
  classical
  obtain ⟨γ, hγ, -⟩ := riemann (k := k) (F := F)
  set N : ℤ := max γ 0 + 1 with hN
  set D : Dv k F := Finsupp.single V N with hD
  have h1 := hγ D
  rw [deg_single] at h1
  have h2 : 1 < Module.finrank k (RiemannRochSubmodule₅ D) := by
    rw [← riemannRochDim_eq_finrank]
    have : (2 : ℤ) ≤ dm k (LL D) := by omega
    omega
  set K1 : Submodule k F := k ∙ (1 : F) with hK1
  have hnle : ¬ RiemannRochSubmodule₅ D ≤ K1 := fun hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at this
    omega
  obtain ⟨f, hfL, hfK⟩ := SetLike.not_le_iff_exists.mp hnle
  have hf0 : f ≠ 0 := fun h => hfK (h ▸ K1.zero_mem)
  rcases (mem_riemannRochSpace D f).mp hfL with h | hf
  · exact absurd h hf0
  have hW : ∀ W : Place k F, W ≠ V → 0 ≤ ord W f := fun W hW => by
    have h3 := hf W
    have h4 : D W = 0 := by rw [hD, Finsupp.single_apply, if_neg (Ne.symm hW)]
    rw [h4, neg_zero] at h3
    exact h3
  refine ⟨f, ?_, hW⟩
  by_contra hV
  push Not at hV
  obtain ⟨c, hc⟩ := const_of_regular (fun W => if h : W = V then (by rw [h]; exact hV) else hW W h)
  exact hfK (by rw [hc, Algebra.algebraMap_eq_smul_one]; exact K1.smul_mem c (Submodule.mem_span_singleton_self 1))

variable {F' : Type} [Field F'] [Algebra F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem ps_tower (f : F) : Module.finrank k⟮algebraMap F F' f⟯ F' = Module.finrank k⟮f⟯ F * Module.finrank F F' := by
  let K := k⟮f⟯
  rw [Module.finrank_mul_finrank K F F']
  have heq : k⟮algebraMap F F' f⟯ = K.map (IsScalarTower.toAlgHom k F F') := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [heq]
  exact (Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom k F F')).toRingEquiv
    (RingEquiv.refl F') (by ext x; rfl)).symm

variable (F') in
theorem ps_fund_one (V : Place k F) (t : F) (ht : IsUnif V t) :
    {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}.Finite ∧
    (∀ V' : Place k F', V'.1.comap (algebraMap F F') = V.1 → 1 ≤ ord V' (algebraMap F F' t)) ∧
    ∑ᶠ V' ∈ {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}, ord V' (algebraMap F F' t) =
      Module.finrank F F' := by
  classical
  set S := {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1} with hS
  obtain ⟨f, hfV, hfW⟩ := ps_pole V
  set m := -ord V f with hm
  have hmpos : 0 < m := by omega
  have hord : ∀ V' : Place k F', max 0 (-ord V' (algebraMap F F' f)) =
      S.indicator (fun V' => m * ord V' (algebraMap F F' t)) V' := by
    intro V'
    rw [Set.indicator_apply]
    by_cases h : V' ∈ S
    · rw [if_pos h, ps_ord h ht f]
      have := ps_e_pos h ht
      rw [max_eq_right (by nlinarith)]
      ring
    · rw [if_neg h]
      obtain ⟨s, hs⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (placeBelowExtension F V')
      rw [ps_ord (comap_eq_placeBelowExtension V') hs f]
      have hne : placeBelowExtension F V' ≠ V := fun h' => h (ps_over_iff.mpr h')
      have := hfW _ hne
      have := ps_e_pos (comap_eq_placeBelowExtension V') hs
      exact max_eq_left (by nlinarith)
  have hfin : S.Finite := (ord_finite (k := k) (F := F') (algebraMap F F' f)).subset fun V' hV' => by
    simp only [Function.mem_support]
    rw [ps_ord hV' ht f]
    have := ps_e_pos hV' ht
    exact mul_ne_zero (by omega) (by omega)
  have htr : Transcendental k f := fun halg => by
    obtain ⟨c, hc⟩ := const_of_algebraic halg
    rw [hc, ord_const] at hfV
    omega
  have htr' : Transcendental k (algebraMap F F' f) := fun halg => htr
    ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F F') (algebraMap F F').injective).mp halg)
  obtain ⟨-, hpr⟩ := finrank_eq_deg_poleDivisor₂ htr
  rw [deg_poleDivisor_eq_finsum] at hpr
  obtain ⟨-, hpr'⟩ := finrank_eq_deg_poleDivisor₂ htr'
  rw [deg_poleDivisor_eq_finsum] at hpr'
  have hpr1 : (Module.finrank k⟮f⟯ F : ℤ) = m := by
    rw [hpr, finsum_eq_single _ V (fun W hW => by have := hfW W hW; exact max_eq_left (by omega))]
    exact max_eq_right (by omega)
  have hpr2 : (Module.finrank k⟮algebraMap F F' f⟯ F' : ℤ) = m * ∑ᶠ V' ∈ S, ord V' (algebraMap F F' t) := by
    rw [hpr', finsum_congr hord, ← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]
  refine ⟨hfin, fun V' hV' => ps_e_pos hV' ht, ?_⟩
  have h3 : m * ∑ᶠ V' ∈ S, ord V' (algebraMap F F' t) = m * (Module.finrank F F' : ℤ) := by
    rw [← hpr2, ps_tower, Nat.cast_mul, hpr1]
  exact mul_left_cancel₀ hmpos.ne' h3

variable (F') in
theorem ps_fund (V : Place k F) : ∃ S : Finset (Place k F'), (∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V) ∧
    ∀ f : F, ∑ W ∈ S, ord W (algebraMap F F' f) = Module.finrank F F' * ord V f := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  obtain ⟨h1, -, h3⟩ := ps_fund_one F' V t ht
  refine ⟨h1.toFinset, fun W => by rw [Set.Finite.mem_toFinset]; exact ps_over_iff, fun f => ?_⟩
  rw [← h3, finsum_mem_eq_finite_toFinset_sum _ h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun W hW => ps_ord (h1.mem_toFinset.1 hW) ht f

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
