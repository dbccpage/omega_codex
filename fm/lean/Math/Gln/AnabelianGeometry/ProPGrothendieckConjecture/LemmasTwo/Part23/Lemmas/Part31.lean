import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part33

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SO.FiniteOrbits₃ (HasFiniteCyclicOrbit)
open ProPGrothendieck.SO.C (exists_surface_generators_dual_basis exists_Cr_subset_of_isOpen)
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] (U : Subgroup Q) (O : Subgroup U)
def tlE : O ≃* O.map U.subtype where
  toFun y := ⟨y.1.1, y.1, y.2, rfl⟩
  invFun y := ⟨⟨y.1, Subgroup.map_subtype_le _ y.2⟩, by
    obtain ⟨w, hw, e⟩ := y.2
    have : w = ⟨y.1, Subgroup.map_subtype_le _ y.2⟩ := Subtype.ext (show w.1 = y.1 from e)
    exact this ▸ (show w ∈ O from hw)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem tlE_c : Continuous (tlE U O) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
theorem tlE_s : Continuous (tlE U O).symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
end
theorem irreducibleLayerConsequence_of_lemmas (s0 : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), ∃ N : OpenSubgroup Y.Q, ∀ κ : MulAut Y.Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ N) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (tf : IrreducibleLayersOfThisForm) : TL := by
  intro p _ Y E _ _ _ α cα iG nf ⟨U', cr, ns⟩ U
  obtain ⟨h, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y U.isOpen
  have cU : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 (U.toSubgroup.isClosed_of_isOpen U.isOpen).isCompact
  let Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := U.toSubgroup, g := h, a := x ∘ .inl, b := x ∘ .inr, odd := Y.odd, pro := SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y _ U.isOpen, sf := sf }
  have oS := isOpen_subgroupStabilizerOfAction₂ cα U
  have cS : CompactSpace (subgroupStabilizerOfAction α U.toSubgroup) := isCompact_iff_compactSpace.1 ((subgroupStabilizerOfAction α U.toSubgroup).isClosed_of_isOpen oS).isCompact
  have pf : MeasureValuedCocycles.Pf (subgroupStabilizerOfAction α U.toSubgroup) := {}
  obtain ⟨U₀, c0, l0⟩ := exists_Cr_subset_of_isOpen Y' (W := Subtype.val ⁻¹' (U' : Set Y.Q)) (cr.1.preimage continuous_subtype_val) (one_mem U')
  have inn : (MulAut.conj (G := U.toSubgroup)).range ≤ (stabilizerRestrictedAction α U.toSubgroup).range := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨e, he⟩ := iG ⟨u.1, rfl⟩
    refine ⟨⟨e, fun y => ?_⟩, MulEquiv.ext fun y => Subtype.ext ?_⟩
    · rw [he, MulAut.conj_apply]
      exact ⟨fun m => by simpa [mul_assoc] using U.mul_mem (U.mul_mem (U.inv_mem u.2) m) u.2, fun m => U.mul_mem (U.mul_mem u.2 m) (U.inv_mem u.2)⟩
    · change α e y.1 = _
      rw [he]
      rfl
  obtain ⟨O', co, ⟨-, k, k1, k2⟩, ir⟩ := exists_irreducible_layer_over_top fn tf Y' (s0 p Y') (stabilizerRestrictedAction α U.toSubgroup)
    (Continuous.subtype_mk (cα.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))) _) inn
    (fun z f => Subtype.ext (nf _ (fo_of_fo_restrictedAction cα U z f))) U₀ c0 fun sv => ns (sv_range_of_sv_restrictedAction cα U cr c0 (by rintro _ ⟨u, hu, rfl⟩; exact l0 hu) sv)
  refine ⟨⟨Subgroup.map U.toSubgroup.subtype O', by
    change IsOpen (Subtype.val '' (O' : Set U.toSubgroup))
    exact U.isOpen.isOpenMap_subtype_val _ co.1⟩, ⟨Subgroup.map_subtype_le _, k, fun y hy => ⟨⟨y, hy⟩ ^ p ^ k, k1 ⟨y, hy⟩ trivial, rfl⟩, fun l cl y hy => ?_⟩, ?_⟩
  · obtain ⟨w, hw, e⟩ := hy
    exact k2 (l.comp (⊤ : Subgroup U.toSubgroup).subtype) (cl.comp continuous_subtype_val) ⟨y, trivial⟩ ((Subtype.ext (show w.1 = y.1 from e) : w = y) ▸ (show w ∈ O' from hw))
  · refine irreducible_character_of_iso (tlE U.toSubgroup O') (tlE_c _ _) (tlE_s _ _) _ _ ?_ ir
    rintro k ⟨⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, e⟩, f⟩
    exact ⟨⟨_, ⟨_, ⟨s.1, rfl⟩, rfl⟩, fun y => congrArg Subtype.val (e ((tlE U.toSubgroup O').symm y))⟩,
      fun l cl y => by simpa using f (l.comp (tlE U.toSubgroup O').toMonoidHom) (cl.comp (tlE_c _ _)) ((tlE U.toSubgroup O').symm y)⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
