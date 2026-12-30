import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem semilinear_mem_of_mem_span {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (δ : K → K) (T : V →+ V) (h : ∀ c w, T (c • w) = δ c • T w) {S : Set V} {A : Submodule K V} (k : ∀ w ∈ S, T w ∈ A) :
    ∀ w ∈ Submodule.span K S, T w ∈ A := fun _ m =>
  Submodule.span_induction (p := fun w _ => T w ∈ A) k (by simp) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun _ _ _ a => by rw [h]; exact A.smul_mem _ a) m
section
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [CommRing K] (φ : MulAut O) (δ : K ≃+* K)
def nsT : (O → K) →+ (O → K) := ⟨⟨fun w x => δ (w (φ x)), funext fun _ => map_zero δ⟩, fun _ _ => funext fun _ => map_add δ _ _⟩
omit [TopologicalSpace O] in
theorem semilinearTransport_smul (c : K) (w : O → K) : nsT φ δ (c • w) = δ c • nsT φ δ w := funext fun _ => map_mul δ _ _
variable {φ δ} {θ χ : O →* R} {a : R →+* K} {γ : R ≃+* R} (e : ∀ r, δ (a r) = a (γ r)) (t : ∀ x, γ (θ (φ x)) = θ x)
include e t
omit [TopologicalSpace O] [TopologicalSpace R] in
theorem semilinearTransport_coboundary : (nsT φ δ fun x => a (θ x) - 1) = fun x => a (θ x) - 1 := funext fun x => by simp [nsT, e, t]
omit [TopologicalSpace O] [TopologicalSpace R] in
theorem semilinearTransport_mem_coboundarySpan : ∀ w ∈ CoboundarySpan θ a, nsT φ δ w ∈ CoboundarySpan θ a := semilinear_mem_of_mem_span δ _ (semilinearTransport_smul φ δ) (by rintro _ rfl; exact Submodule.subset_span (semilinearTransport_coboundary e t))
variable (cφ : Continuous φ) (cγ : Continuous γ)
include cφ cγ
omit e in
theorem cocycle_semilinear_comp {z : O → R} (h : IsContinuousCocycle₃ θ z) : IsContinuousCocycle₃ θ fun x => γ (z (φ x)) := ⟨cγ.comp (h.1.comp cφ), fun x y => by simp only [map_mul φ, h.2, map_add, map_mul, t]⟩
theorem semilinearTransport_mem_cocycleSpan : ∀ w ∈ CocycleSpan θ a, nsT φ δ w ∈ CocycleSpan θ a := semilinear_mem_of_mem_span δ _ (semilinearTransport_smul φ δ) (by
  rintro _ ⟨z, h, rfl⟩
  exact Submodule.subset_span ⟨_, cocycle_semilinear_comp t cφ cγ h, funext fun x => e _⟩)
theorem prodMap_mem_extensionCocycleSpan (t' : ∀ x, γ (χ (φ x)) = χ x) (m : O → R) : ∀ w ∈ ExtensionCocycleSpan θ a χ m, ((nsT φ δ).prodMap (nsT φ δ)) w ∈ ExtensionCocycleSpan θ a χ fun x => γ (m (φ x)) :=
  semilinear_mem_of_mem_span δ _ (fun c w => Prod.ext (semilinearTransport_smul φ δ c w.1) (semilinearTransport_smul φ δ c w.2)) (by
    rintro _ ⟨c, b, h, k, l, rfl⟩
    exact Submodule.subset_span ⟨fun x => γ (c (φ x)), _, cocycle_semilinear_comp t cφ cγ h, cγ.comp (k.comp cφ), fun x y => by simp only [map_mul φ, l, map_add, map_mul, t, t'],
      Prod.ext (funext fun x => e _) (funext fun x => e _)⟩)
theorem splitting_transport_of_semilinear (cφ' : Continuous φ.symm) (cγ' : Continuous γ.symm) (t' : ∀ x, γ (χ (φ x)) = χ x) {m : O → R} {κ : M → O → O} (n : ∀ u, ∃ v, ∀ x, κ v (φ x) = φ (κ u x)) (h : CocycleExtensionSplits θ a χ m κ) :
    CocycleExtensionSplits θ a χ (fun x => γ (m (φ x))) κ := by
  obtain ⟨s, h1, h2⟩ := h
  have e' : ∀ r, δ.symm (a r) = a (γ.symm r) := fun r => δ.symm_apply_eq.2 (by rw [e, γ.apply_symm_apply])
  have u' : ∀ x, γ.symm (θ (φ.symm x)) = θ x := fun x => γ.symm_apply_eq.2 (by rw [← t, φ.apply_symm_apply])
  have p : ∀ x, γ ((χ * θ) (φ x)) = (χ * θ) x := fun x => by simp [t, t']
  have i : ∀ w, nsT φ δ (nsT φ.symm δ.symm w) = w := fun w => funext fun x => by simp [nsT]
  refine ⟨⟨((nsT φ δ).comp (s.toAddMonoidHom.comp (nsT φ.symm δ.symm))).toAddHom, fun c w => ?_⟩, fun b hb => ?_, ?_⟩
  · show nsT φ δ (s (nsT φ.symm δ.symm (c • w))) = c • nsT φ δ (s (nsT φ.symm δ.symm w))
    rw [semilinearTransport_smul, map_smul, semilinearTransport_smul, δ.apply_symm_apply]
  · obtain ⟨k1, k2⟩ := h1 _ (semilinearTransport_mem_cocycleSpan (φ := φ.symm) e' u' cφ' cγ' b hb)
    refine ⟨?_, fun u => ?_⟩
    · have := prodMap_mem_extensionCocycleSpan e t cφ cγ t' m _ k1
      rwa [AddMonoidHom.coe_prodMap, Prod.map_apply, i] at this
    obtain ⟨v, hv⟩ := n u
    have := semilinearTransport_mem_coboundarySpan e p _ (k2 v)
    rw [map_sub] at this
    show nsT φ δ (s (nsT φ.symm δ.symm (b ∘ κ u))) - nsT φ δ (s (nsT φ.symm δ.symm b)) ∘ κ u ∈ _
    convert this using 2
    · refine congrArg _ (congrArg _ (funext fun x => ?_))
      obtain ⟨x, rfl⟩ := φ.surjective x
      simp [nsT, hv]
    · exact funext fun x => by simp [nsT, hv]
  · have := semilinearTransport_mem_coboundarySpan e p _ h2
    rw [map_sub] at this
    show nsT φ δ (s (nsT φ.symm δ.symm _)) - _ ∈ _
    rw [semilinearTransport_coboundary (φ := φ.symm) e' u']
    convert this using 2
    exact funext fun x => by simp [nsT, e, t]
end
theorem layer_character_isLocallyConstant {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : IsLocallyConstant ψ := by
  obtain ⟨n, h⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have c : ∀ i, Continuous fun y => (L.l (x⁻¹ * y)).toAdd i := fun i => (continuous_apply i).comp (continuous_toAdd.comp (L.l.continuous.comp (continuous_const_mul _)))
  have : ∀ᶠ y in nhds x, ∀ i, ‖(L.l (x⁻¹ * y)).toAdd i‖ < (p : ℝ) ^ (-n : ℤ) := eventually_all.2 fun i =>
    ((c i).norm.continuousAt (x := x)).eventually_lt continuousAt_const (by simpa using pow_pos (Nat.cast_pos (α := ℝ).2 (Fact.out : p.Prime).pos) n)
  filter_upwards [this] with y k
  rw [← mul_inv_cancel_left x y, map_mul, h _ fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (k i).le), mul_one]
theorem extensionSplittingStatement_of_hypotheses (_r0 : R0) (_zv : CocyclesFromValues) (_bc : UniversalCharacterBaseChange) (hs : HS) (_bu : BU) (tt : TT) : ExtensionSplittingStatement := by
  intro p _ E _ _ _ W hp ax L o Φ N _ χ χ' m ok fx _ _ c c' n1 _ z sl
  refine tt p E W hp ax L o Φ N χ χ' {m | IsContinuousCocycle₃ χ m ∧ CocycleExtensionSplits (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N)} ok fx c c' n1 ?_ (fun _ h => h) m ⟨z, sl⟩
  have st : ∀ χ : L.O →* o, L.IsFiniteOrderMovingCharacter χ → ∀ᶠ x in nhds (1 : E), ∀ y, χ (L.κ x y) = χ y := fun χ c => by
    obtain ⟨U, V, _, _, ρ, π, h, s, -⟩ := (hs p E W hp ax L (up χ) ((layer_character_isLocallyConstant c).comp Subtype.val)).1
    filter_upwards [s.1.mem_nhds U.one_mem] with x m y
    exact Subtype.ext (congrFun ((h x).1 m) y)
  have ck : ∀ x, Continuous (L.κ x) := fun x => (L.j.continuous.isClosedEmbedding L.inj).isInducing.continuous_iff.2
    ((show Continuous fun y => x * L.j y * x⁻¹ by fun_prop).congr fun y => (L.act x y).symm)
  have cg : ∀ x, Continuous (Φ.γ x) := fun x => Φ.ct.2.comp (Continuous.prodMk_right x)
  have gc : ∀ x (r : o), Φ.γ x (C r) = C r := fun x r => (Φ.γ x).commutes r
  filter_upwards [st χ c, st χ' c', ok.2.1.2.2.mem_nhds (one_mem _)] with x h h' n m ⟨z, sl⟩
  refine ⟨⟨z.1.comp (ck x), fun u v => by simp only [Function.comp_apply, map_mul, z.2, h]⟩, ?_⟩
  have := splitting_transport_of_semilinear (φ := L.κ x) (γ := (Φ.γ x⁻¹).toRingEquiv) (IsFractionRing.ringEquivOfRingEquiv_algebraMap _) (fun y => by
      show Φ.γ x⁻¹ (C (χ' _) * Φ.θ _) = C (χ' y) * Φ.θ y
      rw [map_mul, gc, h', Φ.eqv]; simp) (ck x) (cg _) (by simpa using ck x⁻¹) (by rw [map_inv]; exact cg x) (fun y => (gc _ _).trans (congrArg C (h y)))
    (fun u => ⟨⟨x * u * x⁻¹, (Subgroup.mem_normalizer_iff.1 n u).1 u.2⟩, fun y => by simp [ProfiniteLayer.k]⟩) sl
  convert this using 1
  exact funext fun y => (gc _ _).symm
end ProPGrothendieck.MarkedExtensions₂.B
