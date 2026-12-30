import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SO.FiniteOrbits₃ (HasFiniteCyclicOrbit)
open ProPGrothendieck.SO.C (Ke_of_Cr isForm_comp_of_isOpenInvariant Ho_of_mem_span Ho_indicator_and_eq_zero_of_restrict)
theorem irreducible_character_of_iso {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type} [Group V₁] [TopologicalSpace V₁] [Group V₂] [TopologicalSpace V₂] (ε : V₁ ≃* V₂) (c1 : Continuous ε) (c2 : Continuous ε.symm) (T₁ : Set (V₁ → V₁)) (T₂ : Set (V₂ → V₂))
    (h : ∀ k ∈ T₁, ε ∘ k ∘ ε.symm ∈ T₂)
    (H : ∃ ψ : V₁ →* ℂ_[p], Continuous ψ ∧ ψ ≠ 1 ∧ ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ T₁, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ) :
    ∃ ψ : V₂ →* ℂ_[p], Continuous ψ ∧ ψ ≠ 1 ∧ ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ T₂, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ := by
  obtain ⟨ψ, c, n, w⟩ := H
  let L : (V₂ → ℂ_[p]) ≃ₗ[ℂ_[p]] (V₁ → ℂ_[p]) := LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] ε.toEquiv
  have hL : ∀ f, L.toLinearMap f = f ∘ ε := fun _ => rfl
  have b : (TwistedCoboundaries (ψ.comp ε.symm.toMonoidHom)).map L.toLinearMap = TwistedCoboundaries ψ := by
    rw [TwistedCoboundaries, TwistedCoboundaries, Submodule.map_span, Set.image_singleton, hL]
    congr 2
    funext u
    simp
  have z : (ContinuousTwistedCocycles (ψ.comp ε.symm.toMonoidHom)).map L.toLinearMap = ContinuousTwistedCocycles ψ := by
    rw [ContinuousTwistedCocycles, ContinuousTwistedCocycles, Submodule.map_span]
    congr 1
    ext f
    constructor
    · rintro ⟨f, ⟨a, e⟩, rfl⟩
      exact ⟨a.comp c1, fun u v => by simpa [hL] using e (ε u) (ε v)⟩
    · rintro ⟨a, e⟩
      exact ⟨f ∘ ε.symm, ⟨a.comp c2, fun u v => by simpa using e (ε.symm u) (ε.symm v)⟩, funext fun u => by simp [hL]⟩
  refine ⟨ψ.comp ε.symm.toMonoidHom, c.comp c2, fun e => n (MonoidHom.ext fun u => by simpa using DFunLike.congr_fun e (ε u)), fun W a d s => ?_⟩
  have := w (W.map L.toLinearMap) (b ▸ Submodule.map_mono a) (z ▸ Submodule.map_mono d) (by
    rintro k hk _ ⟨f, m, rfl⟩
    exact ⟨f ∘ (ε ∘ k ∘ ε.symm), s _ (h k hk) f m, funext fun u => by simp [hL]⟩)
  exact this.imp (fun e => Submodule.map_injective_of_injective L.injective (e.trans b.symm)) fun e => Submodule.map_injective_of_injective L.injective (e.trans z.symm)
section
variable {Q E : Type} [Group Q] [Group E] (α : E →* MulAut Q) (U : Subgroup Q)
def subgroupStabilizerOfAction : Subgroup E where
  carrier := {e | ∀ y, α e y ∈ U ↔ y ∈ U}
  one_mem' := fun y => by simp
  mul_mem' := fun {a b} ha hb y => by rw [map_mul, MulAut.mul_apply]; exact (ha _).trans (hb y)
  inv_mem' := fun {a} ha y => by rw [← ha, map_inv, MulAut.apply_inv_self]
def stabilizerRestrictedAction : subgroupStabilizerOfAction α U →* MulAut U := .mk' (fun e => ⟨(α e.1).toEquiv.subtypeEquiv fun y => (e.2 y).symm, fun y z => Subtype.ext (map_mul (α e.1) _ _)⟩)
  fun a b => MulEquiv.ext fun y => Subtype.ext (show α (a * b).1 y.1 = α a.1 (α b.1 y.1) by rw [Subgroup.coe_mul, map_mul]; rfl)
end
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {α : E →* MulAut Y.Q} (cα : Continuous fun z : E × Y.Q => α z.1 z.2) (U : OpenSubgroup Y.Q)
include cα
theorem isOpen_subgroupStabilizerOfAction₂ : IsOpen (subgroupStabilizerOfAction α U.toSubgroup : Set E) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have ev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e (q : Y.Q) => q⁻¹ * α e q ∈ U) fun q _ =>
    ((continuous_snd.inv.mul cα).tendsto' _ 1 (by simp)).eventually_mem U.mem_nhds_one
  exact ev.mono fun e t y => by simpa using U.toSubgroup.mul_mem_cancel_right (y := y) (t y trivial)
theorem fo_of_fo_restrictedAction (z : U.toSubgroup) (f : HasFiniteCyclicOrbit (stabilizerRestrictedAction α U.toSubgroup) z) : HasFiniteCyclicOrbit α z.1 := by
  unfold HasFiniteCyclicOrbit at *
  rw [show (1 : E) = ((1 : subgroupStabilizerOfAction α U.toSubgroup) : E) from rfl, ← ((isOpen_subgroupStabilizerOfAction₂ cα U).isOpenEmbedding_subtypeVal).map_nhds_eq, eventually_map]
  refine f.mono fun e ⟨q, m⟩ => ⟨q.1, ?_⟩
  change ((stabilizerRestrictedAction α U.toSubgroup e z : U.toSubgroup) : Y.Q) ∈ closure ((Subgroup.zpowers (q.1 * z.1 * q.1⁻¹) : Subgroup Y.Q) : Set Y.Q)
  exact map_mem_closure continuous_subtype_val m (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
theorem sv_range_of_sv_restrictedAction {U' : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup U') {U₀ : Subgroup U.toSubgroup} (c0 : IsOpenCharacteristicSubgroup U₀) (le : U₀.map U.toSubgroup.subtype ≤ U')
    (sv : VirtuallySolubleAction.IsVirtuallySolubleOn (stabilizerRestrictedAction α U.toSubgroup).range {l : U.toSubgroup → ℂ_[p] | IsZeroExtendedHom U₀ l}) : VirtuallySolubleAction.IsVirtuallySolubleOn α.range {l : Y.Q → ℂ_[p] | IsZeroExtendedHom U' l} := by
  have cP : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K, kl, d, i, v⟩ := sv
  have o' : IsOpen (U₀.map U.toSubgroup.subtype : Set Y.Q) := by
    rw [Subgroup.coe_map]
    exact U.isOpen.isOpenMap_subtype_val _ c0.1
  refine ⟨(K.comap (stabilizerRestrictedAction α U.toSubgroup)).map (α.comp (subgroupStabilizerOfAction α U.toSubgroup).subtype), by rintro _ ⟨b, -, rfl⟩; exact ⟨b.1, rfl⟩, d, fun z => ?_, ?_⟩
  · rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap] at z
    have := Subgroup.relIndex_eq_zero_of_le_left (H := (K.comap (stabilizerRestrictedAction α U.toSubgroup)).map (subgroupStabilizerOfAction α U.toSubgroup).subtype) (by rintro _ ⟨b, m, rfl⟩; exact ⟨b, m, rfl⟩) z
    rw [Subgroup.relIndex_top_right, Subgroup.index_map_subtype, Subgroup.index_comap] at this
    rcases mul_eq_zero.1 this with a | a
    · exact i a
    · have := (subgroupStabilizerOfAction α U.toSubgroup).quotient_finite_of_isOpen (isOpen_subgroupStabilizerOfAction₂ cα U)
      exact Subgroup.index_ne_zero_of_finite a
  · rintro _ ⟨k, m, rfl⟩ l hl
    obtain ⟨e, n, rfl⟩ := derivedSeries_le_map_derivedSeries ((α.comp (subgroupStabilizerOfAction α U.toSubgroup).subtype).subgroupMap_surjective _) d m
    have h0 := (Ho_indicator_and_eq_zero_of_restrict hl o' le).1
    have t := v _ ⟨_, map_derivedSeries_le_derivedSeries ((stabilizerRestrictedAction α U.toSubgroup).subgroupComap K) d ⟨e, n, rfl⟩, rfl⟩ (Set.indicator (U₀.map U.toSubgroup.subtype : Set Y.Q) l ∘ Subtype.val)
      ⟨h0.1.comp continuous_subtype_val, fun x n => h0.2.1 _ fun ⟨w, hw, q⟩ => n (Subtype.ext q ▸ hw), fun x a y b => h0.2.2 _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩⟩
    have ce := cP e.1.1
    have hm : IsZeroExtendedHom U' (l ∘ α e.1.1 - l) := Ho_of_mem_span (Submodule.sub_mem _ (Submodule.subset_span (isForm_comp_of_isOpenInvariant hl ce (Ke_of_Cr cr ce))) (Submodule.subset_span hl))
    refine sub_eq_zero.1 ((Ho_indicator_and_eq_zero_of_restrict hm o' le).2 ?_)
    rintro _ ⟨u, hu, rfl⟩
    have q : (U₀.map U.toSubgroup.subtype : Set Y.Q).indicator l (stabilizerRestrictedAction α U.toSubgroup e.1 u).1 = (U₀.map U.toSubgroup.subtype : Set Y.Q).indicator l u.1 := congrFun t u
    have hu' : stabilizerRestrictedAction α U.toSubgroup e.1 u ∈ U₀ := c0.2 _ ((ce.comp continuous_subtype_val).subtype_mk _) u hu
    rw [Set.indicator_of_mem (show (stabilizerRestrictedAction α U.toSubgroup e.1 u).1 ∈ (U₀.map U.toSubgroup.subtype : Set Y.Q) from ⟨_, hu', rfl⟩), Set.indicator_of_mem (show u.1 ∈ (U₀.map U.toSubgroup.subtype : Set Y.Q) from ⟨u, hu, rfl⟩)] at q
    exact sub_eq_zero.2 q
end
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
