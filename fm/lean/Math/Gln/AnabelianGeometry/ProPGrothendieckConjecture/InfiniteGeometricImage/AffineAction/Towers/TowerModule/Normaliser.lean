import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem mem_of_normaliser_fixes_forms {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) {d : Y.Q} (nd : ∀ y, d * y * d⁻¹ ∈ O ↔ y ∈ O) (H : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ y ∈ O, l (d * y * d⁻¹) = l y) : d ∈ O := by
  let N := Subgroup.normalizer (O : Set Y.Q)
  have oN : IsOpen (N : Set Y.Q) := Subgroup.isOpen_mono O.le_normalizer o
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen oN).isCompact
  obtain ⟨h, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y oN
  let Z : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := ⟨N, h, _, _, Y.odd, fun U => let ⟨_, e⟩ := Y.pro ⟨U.toSubgroup.map N.subtype, oN.isOpenMap_subtype_val _ U.isOpen⟩
    ((Nat.dvd_prime_pow hp.out).1 ⟨_, e.symm.trans (Subgroup.index_map_subtype _)⟩).imp fun _ => And.right, sf⟩
  refine mem_of_conj_fixes_homology Y.odd (proP_surfaceGroup Z) (IR.universalStatement_holds p N h _ _ _ Y.odd (proP_surfaceGroup Z) sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun z => q * z * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩))
    (O := O.subgroupOf N) (o.preimage continuous_subtype_val) (d := ⟨d, Subgroup.mem_set_normalizer_iff.2 fun y => (nd y).symm⟩) fun l g y m => ?_
  obtain ⟨f, a, b⟩ := IR.exists_extension_of_additive_on_open o (fun y : O => l ⟨y, O.le_normalizer y.2⟩) (g.1.comp (continuous_subtype_val.subtype_mk _)) fun s t => g.2.2 ⟨s, _⟩ s.2 ⟨t, _⟩ t.2
  exact ((b ⟨_, (nd y).2 m⟩).symm.trans (H f a y m)).trans (b ⟨y, m⟩)
end ProPGrothendieck.SO.A.B
