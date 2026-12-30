import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.AffineChartSpecialisation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_vanishes_on_hyperplane_pairs (CC : Type) [Field CC] [Algebra ℂ_[p] CC] (n : ℕ) (y : Fin n → CC) (_hy : y ≠ 0)
    (htr : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) :
    ∀ (θ : Fin n → CC) (G : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]), AlgebraicIndependent ℂ_[p] θ →
      ∑ j, θ j * y j = 0 →
      (∀ w : Fin n → CC, ∑ j, w j * y j = 0 → MvPolynomial.aeval (Sum.elim θ w) G = 0) →
      ∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y' t w : Fin n → Ω), y' ≠ 0 → Spec p y y' →
        ∑ j, t j * y' j = 0 → ∑ j, w j * y' j = 0 → MvPolynomial.aeval (Sum.elim t w) G = 0 := by
  intro θ G hθ hθy hG Ω _ _ y' t w hy' hsp ht hw
  obtain ⟨a, ha'⟩ := Function.ne_iff.mp hy'
  have ha' : y' a ≠ 0 := ha'
  have ha : y a ≠ 0 := fun h => ha' (by
    simpa using hsp 1 (X a) (isHomogeneous_X _ a) (by simpa using h))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.pos; omega⟩
  have hA := trdeg_affine_range_le_one y a htr
  set u := (y a)⁻¹ • y with hu
  have hua : u a = 1 := inv_mul_cancel₀ ha
  set A := (aeval u : MvPolynomial (Fin (m + 1)) ℂ_[p] →ₐ[ℂ_[p]] CC).range
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[ℂ_[p]] Ω, ∀ f, φ ((aeval u).rangeRestrict f) = aeval ((y' a)⁻¹ • y') f :=
    exists_algHom_range_aeval (p := p) u ((y' a)⁻¹ • y') (aeval_eq_zero_of_specialisation_affine _ _
    (spec_smul_right _ _ (spec_smul_left _ _ hsp _ (inv_ne_zero ha)) _) a hua (inv_mul_cancel₀ ha'))
  let v : Fin (m + 1) → A := fun j => (aeval u).rangeRestrict (X j)
  have hv : ∀ j, (A.val : A →+* CC) (v j) = u j := fun j => aeval_X u j
  have hva : v a = 1 := Subtype.ext ((hv a).trans hua)
  have hφv : ∀ j, (φ : A →+* Ω) (v j) = ((y' a)⁻¹ • y') j := fun j => (hφ (X j)).trans (aeval_X _ j)
  have hθv : ∑ j, θ j * (A.val : A →+* CC) (v j) = 0 := by
    simp only [hv]; rw [hu, sum_mul_smul_apply, hθy, mul_zero]
  have hθe := eval_hyperplaneThroughPointCoords (A.val : A →+* CC) a v hva θ hθv
  have hind : AlgebraicIndependent A (fun l => θ (a.succAbove l)) :=
    algebraicIndependent_of_mem_adjoin hA θ hθ _ (fun j => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨hyperplaneThroughPointCoords a v j, hθe j⟩)
  have : Infinite ℂ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℂ_[p]) Nat.cast_injective
  have : Infinite CC := Infinite.of_injective _ (algebraMap ℂ_[p] CC).injective
  have hH : formOnHyperplanePairs a v G = 0 := by
    apply map_injective (eval₂Hom (A.val : A →+* CC) (fun l => θ (a.succAbove l))) hind
    apply MvPolynomial.funext
    intro x
    rw [eval_formOnHyperplanePairs, map_zero, map_zero, funext hθe]
    apply hG
    have h1 := sig_orth (A.val : A →+* CC) a v hva x
    simp only [hv] at h1
    rw [hu, sum_mul_smul_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero ha)
  have h2 := eval_formOnHyperplanePairs φ a v G (fun l => t (a.succAbove l)) (fun l => w (a.succAbove l))
  rw [hH, map_zero, map_zero,
    funext (eval_hyperplaneThroughPointCoords (φ : A →+* Ω) a v hva t (by simp only [hφv]; rw [sum_mul_smul_apply, ht, mul_zero])),
    funext (eval_hyperplaneThroughPointCoords (φ : A →+* Ω) a v hva w (by simp only [hφv]; rw [sum_mul_smul_apply, hw, mul_zero]))] at h2
  exact h2.symm

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
