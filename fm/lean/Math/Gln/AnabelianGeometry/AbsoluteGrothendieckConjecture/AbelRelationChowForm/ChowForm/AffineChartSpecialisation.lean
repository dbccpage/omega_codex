import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.ExistenceSymmetryUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.HyperplanePairs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC Ω : Type} [Field CC] [Field Ω] [Algebra ℂ_[p] CC] [Algebra ℂ_[p] Ω]

theorem aeval_eq_zero_of_specialisation_affine {n : ℕ} (u : Fin n → CC) (u' : Fin n → Ω) (h : Spec p u u') (a : Fin n) (hu : u a = 1)
    (hu' : u' a = 1) (f : MvPolynomial (Fin n) ℂ_[p]) (hf : aeval u f = 0) : aeval u' f = 0 := by
  let F := ∑ k ∈ Finset.range (f.totalDegree + 1), homogeneousComponent k f * X a ^ (f.totalDegree - k)
  have hF : F.IsHomogeneous f.totalDegree := by
    apply IsHomogeneous.sum
    intro k hk
    have := (homogeneousComponent_isHomogeneous k f).mul (isHomogeneous_X_pow a (f.totalDegree - k))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] at this
  have e : aeval u F = aeval u f := by
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp [F, hu]
  have e' : aeval u' F = aeval u' f := by
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp [F, hu']
  rw [← e']; exact h _ F hF (e.trans hf)

theorem exists_algHom_range_aeval {n : ℕ} (u : Fin n → CC) (u' : Fin n → Ω)
    (h : ∀ f : MvPolynomial (Fin n) ℂ_[p], aeval u f = 0 → aeval u' f = 0) :
    ∃ φ : (aeval u : MvPolynomial (Fin n) ℂ_[p] →ₐ[ℂ_[p]] CC).range →ₐ[ℂ_[p]] Ω,
      ∀ f, φ ((aeval u).rangeRestrict f) = aeval u' f := by
  refine ⟨AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective (aeval u)) (aeval u') ?_, fun f => ?_⟩
  · intro f hf
    exact h f (congrArg Subtype.val (RingHom.mem_ker.mp hf))
  · exact AlgHom.liftOfSurjective_apply _ _ _ _ f

theorem trdeg_affine_range_le_one {n : ℕ} (y : Fin n → CC) (a : Fin n) (htr : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) :
    Algebra.trdeg ℂ_[p] (aeval ((y a)⁻¹ • y) : MvPolynomial (Fin n) ℂ_[p] →ₐ[ℂ_[p]] CC).range ≤ 1 := by
  have hle : (aeval ((y a)⁻¹ • y) : MvPolynomial (Fin n) ℂ_[p] →ₐ[ℂ_[p]] CC).range ≤ (L0.Rat p y).toSubalgebra := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨j, a, by simp [div_eq_inv_mul]⟩
  rw [← htr]
  exact trdeg_le_of_injective (Subalgebra.inclusion hle) (Subalgebra.inclusion_injective hle)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
