import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.FixedField

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[RatFunc K] Ω) →* E}
  {KK : Type} [Field KK] {ac : E →* RingAut KK} {j : KK →+* Ω} {F : Subgroup E}

theorem kernelFixedField_action_faithful (hc : Continuous φ) (hs : Function.Surjective φ) (h : IsOntoKernelFixedField φ ac j) {e : E} (he : ac e = 1) : e = 1 := by
  obtain ⟨γ, rfl⟩ := hs e
  refine map_eq_one_of_fixes_kernel_fixedField hc fun w hw => ?_
  obtain ⟨z, rfl⟩ := h.onto w hw
  rw [← h.eqv, he]; rfl

theorem isOpen_stabilizer_fixedField_action (hc : Continuous φ) (hs : Function.Surjective φ) (h : IsOntoKernelFixedField φ ac j) (z : KK) :
    IsOpen {e : E | ac e z = z} := by
  have := on_cpt (K := K) (Ω := Ω)
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have e : {e : E | ac e z = z}ᶜ = φ '' {γ : Ω ≃ₐ[RatFunc K] Ω | γ (j z) = j z}ᶜ := by
    ext e
    constructor
    · intro he
      obtain ⟨γ, rfl⟩ := hs e
      exact ⟨γ, fun h1 => he (j.injective ((h.eqv γ z).trans h1)), rfl⟩
    · rintro ⟨γ, h1, rfl⟩ h2
      exact h1 ((h.eqv γ z).symm.trans (congrArg j h2))
  rw [← isClosed_compl_iff, e]
  exact (((ge_ev_lc (j z)).isOpen_fiber (j z)).isClosed_compl.isCompact.image hc).isClosed

theorem stabilizes_comap_iff_exists_ine (hs : Function.Surjective φ) (h : IsOntoKernelFixedField φ ac j)
    (hF : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, φ γ ∈ F ↔ γ ∈ Geo K Ω) (O : ValuationSubring Ω) (f : F) :
    (∀ z : KK, z ∈ O.comap j ↔ ac f z ∈ O.comap j) ↔ ∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ∧ φ γ = f := by
  constructor
  · intro h1
    obtain ⟨γ, hγ⟩ := hs f
    obtain ⟨δ, h2, h3⟩ := h.cj O (O.comap γ.toRingEquiv.toRingHom) fun z => by
      have h4 := h1 z
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hγ, h.eqv] at h4
      exact h4
    have e : φ (γ * δ) = f := by rw [map_mul, h2, mul_one, hγ]
    exact ⟨γ * δ, ⟨(hF _).1 (e ▸ f.2), h3⟩, e⟩
  · rintro ⟨γ, h1, h2⟩ z
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← h2, h.eqv]
    exact h1.2 _

theorem exists_conj_valuation_ine_image_iff_mem_cyc (hc : Continuous φ) (hs : Function.Surjective φ)
    (hF : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, φ γ ∈ F ↔ γ ∈ Geo K Ω) {O : ValuationSubring Ω} {ν : Ω ≃ₐ[RatFunc K] Ω}
    (hν : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν) {f x : F} (hx : φ ν = ((f * x * f⁻¹ : F) : E)) :
    ∃ O' : ValuationSubring Ω, (∃ G ∈ Geo K Ω, ∀ z : Ω, z ∈ O' ↔ G z ∈ O) ∧
      ∀ u : F, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O' γ ∧ φ γ = u) ↔ u ∈ ProcyclicUniformWeights.Cyc x := by
  have := on_cpt (K := K) (Ω := Ω)
  obtain ⟨G, hG⟩ := hs f
  have hG' : G ∈ Geo K Ω := (hF G).1 (hG ▸ f.2)
  have h0 : ∀ z : Ω, z ∈ O.comap G.toRingEquiv.toRingHom ↔ G z ∈ O := fun z => Iff.rfl
  refine ⟨O.comap G.toRingEquiv.toRingHom, ⟨G, hG', h0⟩, fun u => ?_⟩
  let ψ : (Ω ≃ₐ[RatFunc K] Ω) →* E := (MulAut.conj (f : E)⁻¹).toMonoidHom.comp φ
  have hψ : ∀ γ, ψ γ = (f : E)⁻¹ * φ γ * (f : E)⁻¹⁻¹ := fun γ => rfl
  have hψc : Continuous ψ := by
    show Continuous fun γ => (f : E)⁻¹ * φ γ * (f : E)⁻¹⁻¹
    fun_prop
  have h1 : ψ ν = x := by rw [hψ, hx]; simp [mul_assoc]
  have h2 : u ∈ ProcyclicUniformWeights.Cyc x ↔ (u : E) ∈ (ClosedCyclicSubgroup₂ (ψ ν) : Set E) := by
    show u ∈ closure (Subgroup.zpowers x : Set F) ↔ (u : E) ∈ closure (Subgroup.zpowers (ψ ν) : Set E)
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, h1,
      show (x : E) = F.subtype x from rfl, ← MonoidHom.map_zpowers]
    rfl
  rw [h2, closedCyclic_map_eq_image ψ hψc]
  constructor
  · rintro ⟨γ, h3, h4⟩
    refine ⟨_, (hν _).1 (inertia_conj_geometric hG' h0 h3), ?_⟩
    rw [hψ, map_mul, map_mul, map_inv, hG, h4]; simp [mul_assoc]
  · rintro ⟨γ, h3, h4⟩
    refine ⟨_, inertia_conj_geometric (O := O) ((Geo K Ω).inv_mem hG') (fun z => ?_) ((hν γ).2 h3), ?_⟩
    · rw [h0, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    · rw [← h4, hψ, map_mul, map_mul, map_inv, map_inv, map_inv, hG]

omit [CharZero K] in
theorem ne_top_of_place_at_point {O : ValuationSubring Ω} {a : Ω} (h : IsPlaceOverPoint K O a) : O ≠ ⊤ := by
  rintro rfl
  have h1 := h.2.2
  rw [ValuationSubring.mem_nonunits_iff, FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ (X_sub_ne_zero_of_isAlgebraic h.1)] at h1
  exact h1 trivial

theorem exists_ratFunc_onto_geometric_fixedField {k : Type} [Field k] (ι : k →+* Ω) (hι : ∀ z : Ω, IsAlgebraic K z ↔ ∃ s : k, ι s = z) :
    ∃ ψ : RatFunc k →+* Ω, (∀ s : k, ψ (algebraMap k (RatFunc k) s) = ι s) ∧
      ∀ z : Ω, (∀ γ ∈ Geo K Ω, γ z = z) ↔ ∃ f : RatFunc k, ψ f = z := by
  have hm : ∀ s : k, ι s ∈ algebraicClosure K Ω := fun s => mem_algebraicClosure_iff.2 ((hι _).2 ⟨s, rfl⟩)
  let e : k ≃+* AA K Ω := RingEquiv.ofBijective (ι.codRestrict (algebraicClosure K Ω) hm)
    ⟨RingHom.injective _, fun c => by
      obtain ⟨s, hs⟩ := (hι _).1 (mem_algebraicClosure_iff.1 c.2)
      exact ⟨s, Subtype.ext hs⟩⟩
  let T : RatFunc k ≃+* RatFunc (AA K Ω) := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)
  refine ⟨(algebraMap (RatFunc (AA K Ω)) Ω).comp T.toRingHom, fun s => ?_, fun z => ⟨fun h => ?_, ?_⟩⟩
  · show algebraMap (RatFunc (AA K Ω)) Ω (T _) = _
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      Polynomial.mapEquiv_apply, Polynomial.map_C, RatFunc.algebraMap_C, ge_phi_C]
    rfl
  · obtain ⟨f, rfl⟩ := exists_ratFunc_of_geometric_fixed h
    exact ⟨T.symm f, congrArg (algebraMap (RatFunc (AA K Ω)) Ω) (T.apply_symm_apply f)⟩
  · rintro ⟨f, rfl⟩ γ hγ
    exact ge_geo_phi hγ _

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
