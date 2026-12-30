import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.SubfieldDescent

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_subst {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {n δ : ℕ} (Fd : IntermediateField ℂ_[p] CC)
    (U : Fin δ → Fin n → CC) (B : Matrix (Fin n) (Fin n) ℂ_[p])
    (h : ∀ mm, coeff mm (∏ a, ∑ j, C (U a j) * X j : MvPolynomial (Fin n) CC) ∈ Fd) :
    ∀ mm, coeff mm (∏ a, ∑ j, C (∑ l, algebraMap ℂ_[p] CC (B j l) * U a l) * X j :
      MvPolynomial (Fin n) CC) ∈ Fd := by
  obtain ⟨Q, hQ⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap Fd CC)
    (x := (∏ a, ∑ j, C (U a j) * X j : MvPolynomial (Fin n) CC))).2 fun c hc => by
      obtain ⟨mm, -, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.1 hc
      exact ⟨⟨_, h mm⟩, rfl⟩
  intro mm
  have e : (∏ a, ∑ j, C (∑ l, algebraMap ℂ_[p] CC (B j l) * U a l) * X j : MvPolynomial (Fin n) CC) =
      map (algebraMap Fd CC) (bind₁ (fun l => ∑ j, C (algebraMap ℂ_[p] Fd (B j l)) * X j) Q) := by
    rw [map_bind₁, hQ, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, map_C, map_X, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← IsScalarTower.algebraMap_apply]
    ring
  rw [e, CompatibilityTheory.MvPolynomial.coeff_map]
  exact SetLike.coe_mem _

theorem exists_chowForm_chAt_eq_C_mul {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {n : ℕ} (θ : Fin n → CC) (P : MvPolynomial (Fin n) CC)
    (h : ∀ mm, coeff mm P ∈ IntermediateField.adjoin ℂ_[p] (Set.range θ)) :
    ∃ (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c : CC), c ≠ 0 ∧ polynomialInSecondVariables p Ch θ = C c * P := by
  obtain ⟨d, hd, H, hH⟩ := ChowForm.exists_denominator_mul_eq_substFirstVars θ P h
  exact ⟨H, _, hd, hH.symm⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
