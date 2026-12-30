import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.TorsionPointJets.TranslatedVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPointAtEveryPrime
open AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
  AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder MvPowerSeries
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint dz)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)

section
variable {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} {c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B} (M : OneCuspModulePairAtEveryPrime p c) {ξ : Fin (M.d + 1 + M.e) → ℂ_[p]}
  (hξ : ∃ k : ℕ, ∀ i, ξ i ^ p ^ k = 1)

theorem jet_foxDerivative_mul {x y : c.F} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    vectorAtPoint p ξ (M.D (x * y)) = vectorAtPoint p ξ (M.D x) + iwasawaShiftRingHom hξ (th p (M.ab x)) • vectorAtPoint p ξ (M.D y) := by
  have e : M.D (x * y) = M.D x + th p (M.ab x) • M.D y := M.isFoxDerivationMatrix₃.1 x hx y hy
  rw [e, jz_eq_translatedVector hξ, jz_eq_translatedVector hξ, jz_eq_translatedVector hξ, translatedVector_add₂, translatedVector_smul₂]

theorem dz_jz_eq_sub_one {z : c.F} (hz : z ∈ M.V) :
    dz p (fun r : Fin M.R => M.ab (M.b r)) ξ (vectorAtPoint p ξ (M.D z)) = iwasawaShiftRingHom hξ (th p (M.ab z)) - 1 := by
  have h3 := congrArg (iwasawaShiftRingHom hξ) (ClosedSurfaceGroupGalois.CycleJets.cycleJet_fund M.free M.pair M.isFoxDerivationMatrix₃ ⟨z, hz⟩)
  rw [map_sub, map_one, map_sum] at h3
  refine Eq.trans ?_ h3.symm
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_sub, map_one, shZ_apply, shZ_apply, ← iA_eq_zA, ← iA_eq_zA]
  rfl

end

end

end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPointAtEveryPrime
