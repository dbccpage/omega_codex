import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements


noncomputable section

namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I]
variable {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]}
variable (u : IsUniversalCharacterBasis x χ)
include u
omit u
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}

theorem conj_range_of_forallSurfaceLayer_atEveryPrime {T} (H : ForallSurfaceLayerAtEveryPrime T) (p2 : 2 ≤ p) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) : T p O ((↑) '' ((MulAut.conj.range : Subgroup (MulAut O)) : Set (MulAut O))) ⊤ h (fun i => ⟨x i, trivial⟩) (χ.comp (Subgroup.subtype _)) := by
  have := (ub_of_uv hQ u).1
  refine H p O h _ _ _ p2 (ub_of_uv hQ u).2.2.1 u.2.1 le_rfl ?_ ⊤ h _ _ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ ⟨isOpen_univ, ⟨u.2.1.1, Subtype.ext ((ProSigmaSurfaceGroups.rel_comp_map (Subgroup.subtype ⊤) _ _).symm.trans u.2.1.2.1), fun P _ _ g α β r => ?_⟩,
    u.2.2.1.comp continuous_subtype_val, u.2.2.2⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
  · obtain ⟨t, a, b⟩ := u.2.1.2.2 P g α β r
    exact ⟨t.comp (Subgroup.subtype _), ⟨a.1.comp_continuous continuous_subtype_val, a.2⟩, fun s c => by
      rw [← b (s.comp ((MonoidHom.id O).codRestrict (⊤ : Subgroup O) fun _ => Subgroup.mem_top _)) ⟨c.1.comp_continuous (continuous_id.subtype_mk _), c.2⟩]; rfl⟩

end ProPGrothendieck.VirtuallySolubleAction
