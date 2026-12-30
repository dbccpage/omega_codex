import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.DerivativeFromBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_of_vnorm {R : ℕ} {α : Type} {l : Filter α} {X : α → Fin R → ℂ_[p]}
    {w : Fin R → ℂ_[p]} (h : Tendsto (fun σ => vectorSupNorm p (fun i => X σ i - w i)) l (𝓝 0)) :
    Tendsto X l (𝓝 w) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun σ => ?_) h)
  exact le_ciSup (f := fun i => ‖X σ i - w i‖) (Finite.bddAbove_range _) i

theorem semilinearMatrixAction_eq_mulVec {R : ℕ} (V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]) (σ : padicInertiaSubgroup p)
    (x : Fin R → ℂ_[p]) :
    semilinearMatrixAction p V σ x = Matrix.of (V σ) *ᵥ (fun j => σ • x j) := by
  funext i
  simp [semilinearMatrixAction, Matrix.mulVec, dotProduct, tsum_fintype]

theorem inertia_smul_mulVec₂ {R : ℕ} (σ : padicInertiaSubgroup p) (F : Matrix (Fin R) (Fin R) ℂ_[p])
    (a : Fin R → ℂ_[p]) :
    (fun j => σ • (F *ᵥ a) j) = F.map (fun x => σ • x) *ᵥ (fun j => σ • a j) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have e := map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (fun x => F j x * a x)
    Finset.univ
  simp only [map_mul, MulSemiringAction.toRingHom_apply] at e
  convert e using 1 <;> rfl

theorem infiniteMatrixMulVec_eq_mulVec {R : ℕ} (A : Fin R → Fin R → ℂ_[p]) (x : Fin R → ℂ_[p]) :
    infiniteMatrixMulVec p A x = Matrix.of A *ᵥ x := by
  funext i
  simp [infiniteMatrixMulVec, Matrix.mulVec, dotProduct, tsum_fintype]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
