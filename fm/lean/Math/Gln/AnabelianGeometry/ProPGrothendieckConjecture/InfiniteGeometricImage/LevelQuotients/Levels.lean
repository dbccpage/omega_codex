import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GenusZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.Main

noncomputable section
namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem rf_of_markSys_of_proP {p : ℕ} [Fact p.Prime] {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (hp : p ≠ 2) {r k : ℕ} {a' b' : Fin r → R}
    {y : Fin (k + 1) → R} (s' : MarkSys p a' b' y) (u' : ProP p R) : IR.IsHyperbolicCurveGroup p {p} (MarkedSurfaceGroups.In y) := by
  obtain rfl | n := eq_or_ne r 0
  · exact curve_realization_genus_zero hp s' u'
  refine by_contra fun H => MarkedSurfaceGroups.existsMemberAllMovingTypes_holds p r k 1 hp (fun e => (n e).elim) le_rfl ?_
  intro Ω Q E _ _ _ F _ A S _ _ _ _ _ _ _ _ _ _ g n a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 e e' t o
  subst e e'
  have : T2Space Q := .of_injective_continuous c2 c1
  have G := MarkedSurfaceGroups.markedCurveFamilies_head p ℚ_[p] hp (MarkedSurfaceGroups.Sp_padic₂ p) Ω Q E F A S _ _ a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 o
  obtain ⟨Ω', _, _, _, M, C, -, h, -, mc, -⟩ := G
  refine H (curve_realization_of_same_type s s' (fun U o _ => u ⟨U, o⟩) u' (IR.Rf_of_Mc_reference_curve hp (P := {p}) rfl ?_ mc))
  subst h1
  exact ⟨_, _, inferInstance, (IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 ⟨A, rfl⟩)), ⟨.id _⟩⟩
theorem existsDeepLevels_holds : ExistsDeepLevels₂ := fun _ _ M => ⟨rf_of_markSys_of_proP M.Y.odd M.mk' M.pro, exists_levels_of_curve M.Y.odd (rf_of_markSys_of_proP M.Y.odd M.mk' M.pro)⟩
theorem existsDeepLevels : ExistsDeepLevels₂ := existsDeepLevels_holds
end ProPGrothendieck.SO.M
