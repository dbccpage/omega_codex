import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.WeightRowsDerivative

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cyclotomicCharCp_ne_one₂ {σ : padicInertiaSubgroup p} (h : inertiaCyclotomicChar p σ ≠ 1) : cyclotomicCharCp p σ ≠ 1 := by
  intro hc1
  apply h
  have h2 : (((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
    apply (algebraMap ℚ_[p] ℂ_[p]).injective
    rw [map_one]
    exact hc1
  have h3 : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Subtype.ext (h2.trans PadicInt.coe_one.symm)
  exact Units.val_eq_one.mp h3

theorem derivative_mulVec_eq_self_of_cyclotomic_eigenvector {R : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]} {Th : Fin R → Fin R → ℂ_[p]}
    (hDer : isSenDerivMatrix p H V Th) (y : Fin R → ℂ_[p])
    (hy : ∀ σ ∈ H, Matrix.of (V σ) *ᵥ y = cyclotomicCharCp p σ • y ∧ ∀ j, σ • y j = y j) :
    Matrix.of Th *ᵥ y = y := by
  have hrho : ∀ σ ∈ H, semilinearMatrixAction p V σ y = cyclotomicCharCp p σ • y := fun σ hσ => by
    rw [semilinearMatrixAction_eq_sum, ← (hy σ hσ).1]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, (hy σ hσ).2]
  have hD : hasSenDerivAt p H V y y := by
    refine ⟨c0_fin (p := p) y, H, hH, le_rfl, fun σ hσ h1 => ?_, ?_⟩
    · rw [hrho σ hσ, cyclotomicCharCp, h1]
      simp
    · have hev : ∀ᶠ σ in 𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicChar p σ ≠ 1}] (1 : padicInertiaSubgroup p),
          vectorSupNorm p (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ y i - y i) - y i)
            = 0 := by
        refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
        have hc := cyclotomicCharCp_ne_one₂ p hσ.2
        have hz : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ y i - y i) - y i) =
            fun _ => (0 : ℂ_[p]) := by
          funext i
          rw [hrho σ hσ.1]
          simp only [Pi.smul_apply, smul_eq_mul]
          have e1 : cyclotomicCharCp p σ * y i - y i = (cyclotomicCharCp p σ - 1) * y i := by ring
          rw [e1, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_mul, sub_self]
        rw [hz]
        simp [vectorSupNorm]
      exact Tendsto.congr' (f₁ := fun _ => (0 : ℝ)) (Filter.EventuallyEq.symm hev)
        tendsto_const_nhds
  have h := hDer.1 y y (c0_fin (p := p) y) hD
  rw [infiniteMatrixMulVec_eq_mulVec] at h
  exact h.symm

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
