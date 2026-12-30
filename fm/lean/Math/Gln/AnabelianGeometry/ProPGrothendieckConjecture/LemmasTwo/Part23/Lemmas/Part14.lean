import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.ContinuousAutomorphismTrace

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.IR ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem irreducible_transport_of_mulEquiv {V V' R : Type} [Group V] [TopologicalSpace V] [Group V'] [TopologicalSpace V'] [CommRing R] [TopologicalSpace R] (e : V' ≃* V) (ce : Continuous e) (ce' : Continuous e.symm) (ψ : V →* R)
    {T : Set (V → V)} {T' : Set (V' → V')} (hT : ∀ k ∈ T', e ∘ k ∘ e.symm ∈ T)
    (H : ∀ W, TwistedCoboundaries (ψ.comp e.toMonoidHom) ≤ W → W ≤ ContinuousTwistedCocycles (ψ.comp e.toMonoidHom) → (∀ k ∈ T', ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries (ψ.comp e.toMonoidHom) ∨ W = ContinuousTwistedCocycles (ψ.comp e.toMonoidHom)) (W : Submodule R (V → R))
    (h1 : TwistedCoboundaries ψ ≤ W) (h2 : W ≤ ContinuousTwistedCocycles ψ) (h3 : ∀ k ∈ T, ∀ c ∈ W, c ∘ k ∈ W) : W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ := by
  let L : (V → R) →ₗ[R] (V' → R) := LinearMap.funLeft R R e
  have Li : Function.Injective (Submodule.map L) := Submodule.map_injective_of_injective (LinearMap.funLeft_injective_of_surjective R R e e.surjective)
  have hB : (TwistedCoboundaries ψ).map L = TwistedCoboundaries (ψ.comp e.toMonoidHom) := by
    unfold TwistedCoboundaries
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hZ : (ContinuousTwistedCocycles ψ).map L = ContinuousTwistedCocycles (ψ.comp e.toMonoidHom) := by
    unfold ContinuousTwistedCocycles
    rw [Submodule.map_span]
    congr 1
    ext c
    constructor
    · rintro ⟨d, ⟨a, b⟩, rfl⟩
      exact ⟨a.comp ce, fun u v => (congrArg d (map_mul e u v)).trans (b (e u) (e v))⟩
    · rintro ⟨a, b⟩
      exact ⟨c ∘ e.symm, ⟨a.comp ce', fun u v => by simpa using b (e.symm u) (e.symm v)⟩, funext fun u => congrArg c (e.symm_apply_apply u)⟩
  rcases H (W.map L) (hB ▸ Submodule.map_mono h1) (hZ ▸ Submodule.map_mono h2) (by
      rintro k hk _ ⟨c, hc, rfl⟩
      exact ⟨_, h3 _ (hT k hk) c hc, funext fun u => congrArg (fun z => c (e (k z))) (e.symm_apply_apply u)⟩) with o | o
  · exact .inl (Li (o.trans hB.symm))
  · exact .inr (Li (o.trans hZ.symm))
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {A : Subgroup (MulAut Q)} {N : Subgroup Q}
variable (p A N) in
def iwG : Subgroup (MulAut N) where
  carrier := {k | ⇑k ∈ HomologyTrivialStabilizer₂ p (cs A) N}
  mul_mem' {k k'} a b := (gi_comp (k := ⇑k) (k' := ⇑k') a b : ⇑k ∘ ⇑k' ∈ HomologyTrivialStabilizer₂ p (cs A) N)
  one_mem' := gi_id
  inv_mem' := by
    rintro k ⟨⟨_, ⟨κ, hκ, rfl⟩, e⟩, a⟩
    refine ⟨⟨_, ⟨κ⁻¹, inv_mem hκ, rfl⟩, fun y => ?_⟩, fun l hl y => ?_⟩
    · exact (MulEquiv.eq_symm_apply κ).2 ((e _).symm.trans (congrArg Subtype.val (k.apply_symm_apply y)))
    · exact (a l hl _).symm.trans (congrArg l (k.apply_symm_apply y))
theorem topEquiv_conj_mem_homologyTrivial {k : (⊤ : Subgroup N) → (⊤ : Subgroup N)} (m : k ∈ HomologyTrivialStabilizer₂ p (cs (iwG p A N)) ⊤) : Subgroup.topEquiv ∘ k ∘ Subgroup.topEquiv.symm ∈ HomologyTrivialStabilizer₂ p (cs A) N := by
  obtain ⟨⟨_, ⟨κ, hκ, rfl⟩, e⟩, -⟩ := m
  exact Set.mem_of_eq_of_mem (funext fun v => e (Subgroup.topEquiv.symm v)) hκ
theorem continuous_subgroup_topEquiv : Continuous (Subgroup.topEquiv (G := N)).symm := Continuous.subtype_mk continuous_id _
theorem topEquiv_symm_conj_mem_homologyTrivial (fi : N.index ≠ 0) {k : N → N} (m : k ∈ HomologyTrivialStabilizer₂ p (cs A) N) : (Subgroup.topEquiv (G := N)).symm ∘ k ∘ (Subgroup.topEquiv (G := N)).symm.symm ∈ HomologyTrivialStabilizer₂ p (cs (iwG p A N)) ⊤ := by
  obtain ⟨⟨_, ⟨κ, hκ, rfl⟩, e⟩, a⟩ := id m
  have le : N.map (κ : Q →* Q) ≤ N := by
    rintro _ ⟨y, hy, rfl⟩
    exact Set.mem_of_eq_of_mem (e ⟨y, hy⟩).symm (k ⟨y, hy⟩).2
  have ge : N ≤ N.map (κ : Q →* Q) := Subgroup.relIndex_eq_one.1 (by
    have := Subgroup.relIndex_mul_index le
    rw [Subgroup.index_map_equiv] at this
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fi) (by rw [this, one_mul]))
  let κ' : MulAut N := MulEquiv.ofBijective (MonoidHom.mk' k fun u v => Subtype.ext (by rw [Subgroup.coe_mul, e, e, e, Subgroup.coe_mul, map_mul]))
    ⟨fun u v h => Subtype.ext (κ.injective ((e u).symm.trans ((congrArg Subtype.val h).trans (e v)))), fun y => by
      obtain ⟨z, hz, q⟩ := ge y.2
      exact ⟨⟨z, hz⟩, Subtype.ext ((e _).trans q)⟩⟩
  exact ⟨⟨_, ⟨κ', m, rfl⟩, fun _ => rfl⟩, fun l hl y => a (l.comp (Subgroup.topEquiv (G := N)).symm.toMonoidHom) (hl.comp continuous_subgroup_topEquiv) (Subgroup.topEquiv y)⟩
theorem isIrreducibleAtCharacter_comp_topEquiv (fi : N.index ≠ 0) {ψ : N →* ℂ_[p]} (s : IsIrreducibleAtCharacter (cs A) ψ) : IsIrreducibleAtCharacter (cs (iwG p A N)) (ψ.comp (Subgroup.topEquiv (G := N)).toMonoidHom) :=
  irreducible_transport_of_mulEquiv (Subgroup.topEquiv (G := N)).symm continuous_subgroup_topEquiv continuous_subtype_val (ψ.comp (Subgroup.topEquiv (G := N)).toMonoidHom) (T := HomologyTrivialStabilizer₂ p (cs (iwG p A N)) ⊤) (T' := HomologyTrivialStabilizer₂ p (cs A) N) (fun _ m => topEquiv_symm_conj_mem_homologyTrivial fi m) (by
    rw [show (ψ.comp (Subgroup.topEquiv (G := N)).toMonoidHom).comp (Subgroup.topEquiv (G := N)).symm.toMonoidHom = ψ from MonoidHom.ext fun _ => rfl]
    exact s)
theorem isIrreducibleAtCharacter_of_comp_topEquiv {ψ : N →* ℂ_[p]} (s : IsIrreducibleAtCharacter (cs (iwG p A N)) (ψ.comp (Subgroup.topEquiv (G := N)).toMonoidHom)) : IsIrreducibleAtCharacter (cs A) ψ :=
  irreducible_transport_of_mulEquiv (Subgroup.topEquiv (G := N)) continuous_subtype_val continuous_subgroup_topEquiv ψ (T := HomologyTrivialStabilizer₂ p (cs A) N) (T' := HomologyTrivialStabilizer₂ p (cs (iwG p A N)) ⊤) (fun _ => topEquiv_conj_mem_homologyTrivial) s
end
theorem irreducibleOffFinitelyManyWalls_of_hypotheses (uv : IR.UV) (fx : IR.FX) (jm : IR.SurfaceCohomologyMatrixStatement) (tp : IR.SeriesVanishingAtTorsionPoints) (kb : IR.SurfaceFoxMatrixProducts) (gi : IR.SurfaceIrreducibleIffGram) (bf : VirtuallySolubleAction.BoundedFunctionRingProperties) : IrreducibleOffFinitelyManyWalls := by
  intro p _ Y E _ _ _ α cα inn O ir
  classical
  obtain ⟨h, x, χ, hx⟩ := PowerSeriesLayers.CharacteristicOpenLayers.layer_property_of_as uv (PowerSeriesLayers.In Y.Q) le_rfl PowerSeriesLayers.CharacteristicOpenLayers.inner_le_homologyTrivialAutomorphisms_top O.toSubgroup O.isOpen'
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 (O.toSubgroup.isClosed_of_isOpen O.isOpen').isCompact
  have fi : O.toSubgroup.index ≠ 0 := by
    obtain ⟨e, he⟩ := Y.pro O
    rw [he]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have fr : ∀ {T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop}, IR.ForallSurfaceGroupAutomorphisms T → T p O.toSubgroup (iwG p α.range O.toSubgroup) := fun H =>
    H p O.toSubgroup h (x ∘ .inl) (x ∘ .inr) _ Y.odd (proP_of_isOpen_subgroup₅ (PowerSeriesLayers.CharacteristicOpenLayers.pro Y) O.isOpen') hx.2.1 (by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨_, ⟨MulAut.conj (n : Y.Q), inn ⟨n, rfl⟩, rfl⟩, fun _ => rfl⟩, fun l _ y => by rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm (l n), mul_inv_cancel_right]⟩) (by
      rintro k ⟨⟨_, ⟨_, ⟨e₀, rfl⟩, rfl⟩, e⟩, a⟩
      exact ⟨continuous_induced_rng.2 (((cα.comp (Continuous.prodMk_right e₀)).comp continuous_subtype_val).congr fun y => (e y).symm), fun l m cl cm => by simp only [om, Function.comp_apply, a l cl, a m cm]⟩)
  obtain ⟨h', x', χ', hx'⟩ := fr uv ⊤ isOpen_univ
  have cr : IsOpenCharacteristicSubgroup (⊤ : Subgroup O.toSubgroup) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have ce : Continuous (Subgroup.topEquiv (G := O.toSubgroup)) := continuous_subtype_val
  have ir' : ActsIrreduciblyOnLayer p (cs (iwG p α.range O.toSubgroup)) ⊤ := by
    obtain ⟨ψ, c, n, s⟩ := ir
    exact ⟨ψ.comp (Subgroup.topEquiv (G := O.toSubgroup)).toMonoidHom, (c.comp ce : Continuous (ψ ∘ Subgroup.topEquiv (G := O.toSubgroup))),
      fun z => n (MonoidHom.ext fun y => DFunLike.congr_fun z ((Subgroup.topEquiv (G := O.toSubgroup)).symm y)), isIrreducibleAtCharacter_comp_topEquiv fi s⟩
  obtain ⟨S, s1, s2⟩ := fr (iq_off_finite_of_gram_det_ne_zero fx jm tp kb bf) ⊤ h' x' χ' cr hx' ((fr gi ⊤ h' x' χ' cr hx').1 ir')
  refine ⟨S.image (Subgroup.topEquiv (G := O.toSubgroup)), fun y m => ?_, fun ψ lc n => isIrreducibleAtCharacter_of_comp_topEquiv
    (s2 (ψ.comp (Subgroup.topEquiv (G := O.toSubgroup)).toMonoidHom) (lc.comp_continuous ce) fun y m => n _ (Finset.mem_image_of_mem _ m))⟩
  obtain ⟨y', m', rfl⟩ := Finset.mem_image.1 m
  obtain ⟨l, cl, nl⟩ := s1 y' m'
  exact ⟨l.comp (Subgroup.topEquiv (G := O.toSubgroup)).symm.toMonoidHom, (cl.comp continuous_subgroup_topEquiv : Continuous (l ∘ (Subgroup.topEquiv (G := O.toSubgroup)).symm)), nl⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
