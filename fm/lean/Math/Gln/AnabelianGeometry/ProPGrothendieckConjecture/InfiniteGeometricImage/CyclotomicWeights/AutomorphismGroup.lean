import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.BaseWeights

namespace ProPGrothendieck.SO.S
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR.SingleIrreducibleLayer ProPGrothendieck.VirtuallySolubleAction
theorem au_of_dt_of_exists_openSubgroup_sm (dt : LargeEigenvaluesLargeMultiplier) (sm : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), ∃ U : OpenSubgroup Z.E, ∀ q, ∀ u ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ (Z.j q * u))) : S.CompactAutomorphismMultiplier := by
  intro p _ Y
  obtain ⟨C, -, _, _, _, -, -, -, L, J, -, η, -, li, lift, LJ, cJ, -, -, -, cη, hη, -, -, -, into⟩ := exists_aut_outer_multiplier_open_proP Y dt
  have iJ : Function.Injective J := (injective_iff_map_eq_one J).2 fun q t => (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (fun N o _ => Y.pro ⟨N, o⟩) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.2 q fun s =>
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ((LJ q).symm.trans ((congrArg L t).trans (map_one L))) s)).symm
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  obtain ⟨U, hU⟩ := sm p Y ({ E := C, j := J, κ := L, pr := 1, con := ⟨cJ, iJ, continuous_const⟩, inn := fun e q => ⟨JL e q, rfl⟩ } : Ac Y)
  exact ⟨fun u => (torsion_padicUnits_isOfFinOrder_iff_pow_pred_eq_one Y.odd u).1, C, _, _, ‹_›, L, J, η, U, li, lift, LJ, cJ, cη, hη, into, iJ, hU⟩
end ProPGrothendieck.SO.S
