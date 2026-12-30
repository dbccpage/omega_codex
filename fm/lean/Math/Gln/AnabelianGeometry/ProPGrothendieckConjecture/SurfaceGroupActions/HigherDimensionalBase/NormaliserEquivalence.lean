import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem normaliser_condition_iff : SurfaceActionWeightCriterion.AA fun _ _ _ Z A => IsPotentiallyCurveAction Z A ↔ Z.ExistsTowerActedOn A := by
  intro p _ Y Z A l
  refine ⟨fun ⟨k, hk, C⟩ => weightCriterion_cu_holds p Y Z A l k hk C, fun ⟨T, hT, hB⟩ => ?_⟩
  obtain ⟨U, hU⟩ := hB ∅
  obtain ⟨Z', ex, l1, l2⟩ := weightCriterion_qu_holds p Y Z A l
  obtain ⟨U', hU'⟩ := l2.2 U
  obtain ⟨k, hk, Ω, a, b, c, M, θ, h, c1, c2, c3, c4, c5⟩ := exists_finiteDimensional_cu openImage_fn_holds Z' ex T hT U' fun e he => by
    obtain ⟨e', a1, a2, a3, a4⟩ := hU' e trivial he
    exact a3 ▸ a4 ▸ hU e' a1 a2
  refine ⟨k, hk, Ω, a, b, c, M, θ, h, c1, c2, c3, c4, fun s σ d u ⟨e, he, a1, a2⟩ => c5 s σ d u ?_⟩
  obtain ⟨e', -, b1, b2⟩ := l1.1 e he
  exact ⟨e', b1 ▸ a1, b2 ▸ a2⟩
theorem hasNoFiniteCyclicOrbit_iff_normaliser_condition_top {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) : HasNoFiniteCyclicOrbit Z.j ↔ Z.HasNoStableCyclicClass ⊤ := by
  refine forall₂_congr fun x _ => ?_
  have k : ∀ e (H : Subgroup Y.Q), e * Z.j x * e⁻¹ ∈ H.map Z.j ↔ Z.κ e x ∈ H := fun e H => by
    rw [← (Z.inn e x).1, Subgroup.mem_map_iff_mem Z.con.2.1]
  simp only [k, Ac.HoldsNearOne, Cyc, Subgroup.mem_top, true_imp_iff, not_exists, not_forall, exists_prop]
end ProPGrothendieck.SurfaceActionLimitTower.M
