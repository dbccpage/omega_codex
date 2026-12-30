import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.TranscendenceDegreeOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.FormOnHyperplanePairs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.GeneralPoint

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC Ω : Type} [Field CC] [Field Ω] [Algebra ℂ_[p] CC] [Algebra ℂ_[p] Ω]

theorem exists_chart_algHom_of_specialisation {n : ℕ} (y : Fin n → CC) (y' : Fin n → Ω) (hsp : Spec p y y') (a : Fin n) (ha' : y' a ≠ 0) :
    y a ≠ 0 ∧ ∃ φ : (aeval ((y a)⁻¹ • y) : MvPolynomial (Fin n) ℂ_[p] →ₐ[ℂ_[p]] CC).range →ₐ[ℂ_[p]] Ω,
      ∀ f, φ ((aeval ((y a)⁻¹ • y)).rangeRestrict f) = aeval ((y' a)⁻¹ • y') f := by
  have ha : y a ≠ 0 := fun h => ha' (by
    simpa using hsp 1 (X a) (isHomogeneous_X _ a) (by simpa using h))
  exact ⟨ha, exists_algHom_range_aeval _ _ (aeval_eq_zero_of_specialisation_affine _ _
    (spec_smul_right _ _ (spec_smul_left _ _ hsp _ (inv_ne_zero ha)) _) a (inv_mul_cancel₀ ha)
    (inv_mul_cancel₀ ha'))⟩

theorem specialisation_symm_of_trdeg_one {n : ℕ} (y : Fin n → CC) (htr : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) (y' : Fin n → Ω)
    (hsp : Spec p y y') (htr' : Algebra.trdeg ℂ_[p] (L0.Rat p y') = 1) : Spec p y' y := by
  obtain ⟨c, a, hca⟩ : ∃ c a, Transcendental ℂ_[p] (y' c / y' a) := by
    by_contra h
    have h1 : Algebra.IsAlgebraic ℂ_[p] (L0.Rat p y') := IntermediateField.isAlgebraic_adjoin (by
      rintro _ ⟨j, k, rfl⟩
      exact (not_not.mp fun h' => h ⟨j, k, h'⟩ : IsAlgebraic ℂ_[p] (y' j / y' k)).isIntegral)
    rw [trdeg_eq_zero] at htr'
    exact zero_ne_one htr'
  have ha' : y' a ≠ 0 := fun h => hca (by rw [h, div_zero]; exact isAlgebraic_zero)
  obtain ⟨ha, φ, hφ⟩ := exists_chart_algHom_of_specialisation y y' hsp a ha'
  have hinj := injective_of_trdeg_le_one (trdeg_affine_range_le_one y a htr) φ ((aeval ((y a)⁻¹ • y)).rangeRestrict (X c)) (by
    rw [hφ, aeval_X, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hca)
  intro k f hf h0
  have h1 := hφ f
  rw [aeval_smul_of_isHomogeneous₃ f hf, h0, mul_zero] at h1
  have h2 : aeval ((y a)⁻¹ • y) f = 0 := congrArg Subtype.val (hinj (h1.trans (map_zero φ).symm))
  rw [aeval_smul_of_isHomogeneous₃ f hf] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (inv_ne_zero ha))

theorem finite_specialisations_on_hyperplane {n : ℕ} (y : Fin n → CC) (htr : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) (τ : Fin n → ℂ_[p])
    (hτ : ∑ j, algebraMap ℂ_[p] CC (τ j) * y j ≠ 0) : ∃ S : Finset (Fin n → ℂ_[p]),
      ∀ y' : Fin n → ℂ_[p], Spec p y y' → ∑ j, τ j * y' j = 0 → ∃ q ∈ S, ∃ la : ℂ_[p], y' = la • q := by
  classical
  have key : ∀ a j : Fin n, ∃ P : Polynomial ℂ_[p], P ≠ 0 ∧ ∀ y' : Fin n → ℂ_[p], Spec p y y' →
      ∑ j, τ j * y' j = 0 → y' a ≠ 0 → P.eval (((y' a)⁻¹ • y') j) = 0 := by
    intro a j
    by_cases ha : y a = 0
    · exact ⟨1, one_ne_zero, fun y' hsp _ ha' => absurd ha (exists_chart_algHom_of_specialisation y y' hsp a ha').1⟩
    have hl : (aeval ((y a)⁻¹ • y)).rangeRestrict (pointLinearForm τ) ≠ 0 := fun h => by
      have h2 : aeval ((y a)⁻¹ • y) (pointLinearForm τ) = 0 := congrArg Subtype.val h
      rw [aeval_smul_of_isHomogeneous₃ _ (isHomogeneous_pointLinearForm τ), aeval_pointLinearForm] at h2
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) hτ h2
    obtain ⟨P, hP, hP'⟩ := exists_poly_vanishing_of_trdeg_le_one (trdeg_affine_range_le_one y a htr) _ hl ((aeval ((y a)⁻¹ • y)).rangeRestrict (X j))
    refine ⟨P, hP, fun y' hsp h0 ha' => ?_⟩
    obtain ⟨-, φ, hφ⟩ := exists_chart_algHom_of_specialisation y y' hsp a ha'
    have := hP' φ (by
      rw [hφ, aeval_smul_of_isHomogeneous₃ _ (isHomogeneous_pointLinearForm τ), aeval_pointLinearForm]
      exact mul_eq_zero_of_right _ h0)
    rwa [hφ, aeval_X] at this
  choose P hP hP' using key
  refine ⟨insert 0 (Finset.univ.biUnion fun a => Fintype.piFinset fun j => (P a j).roots.toFinset),
    fun y' hsp h0 => ?_⟩
  by_cases hy' : y' = 0
  · exact ⟨0, Finset.mem_insert_self _ _, 0, by rw [hy', zero_smul]⟩
  obtain ⟨a, ha'⟩ := Function.ne_iff.mp hy'
  have ha' : y' a ≠ 0 := ha'
  refine ⟨(y' a)⁻¹ • y', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
    Fintype.mem_piFinset.mpr fun j => ?_⟩), y' a, by rw [smul_smul, mul_inv_cancel₀ ha', one_smul]⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP a j)]
  exact hP' a j y' hsp h0 ha'

theorem curveSpecialisationProperties_holds : PointsSpecialisationsForms.CurveSpecialisationProperties p := fun CC _ _ n y hy htr =>
  ⟨form_vanishes_on_hyperplane_pairs CC n y hy htr, fun _ _ _ y' h h' => specialisation_symm_of_trdeg_one y htr y' h h', fun τ h => finite_specialisations_on_hyperplane y htr τ h⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
