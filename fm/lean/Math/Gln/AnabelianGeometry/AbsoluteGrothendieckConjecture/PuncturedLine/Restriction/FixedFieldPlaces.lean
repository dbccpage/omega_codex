import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.FixedFieldAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[RatFunc K] Ω) →* E}
  {KK : Type} [Field KK] {ac : E →* RingAut KK} {j : KK →+* Ω} {F : Subgroup E}

omit [CharZero K] in
theorem contains_constants_ne_top_of_conj {O O' : ValuationSubring Ω} {G : Ω ≃ₐ[RatFunc K] Ω} (h : ∀ z : Ω, z ∈ O' ↔ G z ∈ O)
    (hK : ∀ c : K, algebraMap K Ω c ∈ O) (hO : O ≠ ⊤) : (∀ c : K, algebraMap K Ω c ∈ O') ∧ O' ≠ ⊤ := by
  refine ⟨fun c => by rw [h, cl_K]; exact hK c, ?_⟩
  rintro rfl
  refine hO (top_unique fun z _ => ?_)
  have h1 := (h (G.symm z)).1 trivial
  rwa [AlgEquiv.apply_symm_apply] at h1

theorem exists_conj_place_over_puncture (hc : Continuous φ) (hs : Function.Surjective φ)
    (hF : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, φ γ ∈ F ↔ γ ∈ Geo K Ω) {m : ℕ} {y : Fin m → K} {x : Fin (m + 1) → F}
    {ζ : ℕ+ → Ω} (hζ : Sys ζ)
    (hA : ∀ c : Fin m, ∃ (ν : Ω ≃ₐ[RatFunc K] Ω) (f : F), Can K ζ (algebraMap K Ω (y c)) ν ∧
      φ ν = ((f * x c.castSucc * f⁻¹ : F) : E))
    (hI : ∃ (ν : Ω ≃ₐ[RatFunc K] Ω) (f : F), CanI K ζ ν ∧ φ ν = ((f * x (Fin.last m) * f⁻¹ : F) : E)) :
    ∃ O : Fin (m + 1) → ValuationSubring Ω, (∀ c : Fin (m + 1), ((∀ s : K, algebraMap K Ω s ∈ O c) ∧ O c ≠ ⊤) ∧
      ∀ u : F, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K (O c) γ ∧ φ γ = u) ↔ u ∈ ProcyclicUniformWeights.Cyc (x c)) ∧
      ∀ O' : ValuationSubring Ω, (AtI K O' ∨ ∃ c : Fin m, IsPlaceOverPoint K O' (algebraMap K Ω (y c))) →
        ∃ (c : Fin (m + 1)), ∃ G ∈ Geo K Ω, ∀ z : Ω, z ∈ O c ↔ G z ∈ O' := by
  obtain ⟨νI, fI, ⟨OI, a1, a2, a3, a4⟩, a5⟩ := hI
  obtain ⟨PI, ⟨GI, b1, b2⟩, b3⟩ := exists_conj_valuation_ine_image_iff_mem_cyc hc hs hF (canonical_generator_generates_inertia_at_infinity K Ω OI νI ζ ⟨a1, a2⟩ a3 hζ.1 a4) a5
  choose ν f hν c5 using hA
  choose O c1 c3 c4 using hν
  choose P d1 d3 using fun c : Fin m => exists_conj_valuation_ine_image_iff_mem_cyc hc hs hF (canonical_generator_generates_inertia K Ω (O c) _ (ν c) ζ (c1 c) (c3 c) hζ.1 (c4 c)) (c5 c)
  obtain ⟨Q, q1, q2⟩ : ∃ Q : Fin (m + 1) → ValuationSubring Ω, Q (Fin.last m) = PI ∧
      ∀ c : Fin m, Q c.castSucc = P c :=
    ⟨fun i => Fin.lastCases PI P i, Fin.lastCases_last, fun c => Fin.lastCases_castSucc c⟩
  refine ⟨Q, fun c => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [q1]
      exact ⟨contains_constants_ne_top_of_conj b2 a1 fun e => a2 (by rw [e]; trivial), b3⟩
    · rw [q2]
      obtain ⟨G, -, d2⟩ := d1 c
      exact ⟨contains_constants_ne_top_of_conj d2 (c1 c).2.1 (ne_top_of_place_at_point (c1 c)), d3 c⟩
  · rintro O' (h | ⟨c, h⟩)
    · obtain ⟨g, e1, e2⟩ := exists_geometric_conj_places_at_infinity ⟨a1, a2⟩ h
      refine ⟨Fin.last m, g * GI, mul_mem e1 b1, fun z => ?_⟩
      rw [q1, b2, e2, AlgEquiv.mul_apply]
    · obtain ⟨g, e1, e2⟩ := exists_geometric_conj_places_at_point (c1 c) h
      obtain ⟨G, d0, d2⟩ := d1 c
      refine ⟨c.castSucc, g * G, mul_mem e1 d0, fun z => ?_⟩
      rw [q2, d2, e2, AlgEquiv.mul_apply]

theorem geometricTower_fixedField_genus_zero {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k KK] (ι : k →+* Ω)
    (hι : ∀ z : Ω, IsAlgebraic K z ↔ ∃ s : k, ι s = z) (hk : ∀ s : k, j (algebraMap k KK s) = ι s)
    (hc : Continuous φ) (hs : Function.Surjective φ) (h : IsOntoKernelFixedField φ ac j)
    (hF : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, φ γ ∈ F ↔ γ ∈ Geo K Ω) {m : ℕ} {y : Fin m → K} {x : Fin (m + 1) → F}
    {ζ : ℕ+ → Ω} (hζ : Sys ζ) (ho : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Out K y γ → φ γ = 1)
    (hA : ∀ c : Fin m, ∃ (ν : Ω ≃ₐ[RatFunc K] Ω) (f : F), Can K ζ (algebraMap K Ω (y c)) ν ∧
      φ ν = ((f * x c.castSucc * f⁻¹ : F) : E))
    (hI : ∃ (ν : Ω ≃ₐ[RatFunc K] Ω) (f : F), CanI K ζ ν ∧ φ ν = ((f * x (Fin.last m) * f⁻¹ : F) : E)) :
    ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps k (ac.comp F.subtype) ⊥ x 0 := by
  have hG : ∀ f : F, ∃ γ ∈ Geo K Ω, φ γ = f := fun f => by
    obtain ⟨γ, e⟩ := hs f
    exact ⟨γ, (hF γ).1 (e ▸ f.2), e⟩
  have hfix : ∀ z : KK, (∀ f : F, ac f z = z) ↔ ∀ γ ∈ Geo K Ω, γ (j z) = j z := fun z =>
    ⟨fun e γ hγ => by rw [← h.eqv]; exact congrArg j (e ⟨_, (hF γ).2 hγ⟩), fun e f => by
      obtain ⟨γ, h1, h2⟩ := hG f
      exact j.injective (by rw [← h2, h.eqv, e γ h1])⟩
  obtain ⟨ψ, p1, p2⟩ := exists_ratFunc_onto_geometric_fixedField (K := K) ι hι
  obtain ⟨i, hi⟩ := exists_ringHom_lift_of_range_subset j ψ fun f => h.onto _ fun γ hγ =>
    (p2 _).2 ⟨f, rfl⟩ γ ((hF γ).1 (hγ ▸ F.one_mem))
  obtain ⟨O, q1, q2⟩ := exists_conj_place_over_puncture hc hs hF hζ hA hI
  have hpl : ∀ c : Fin (m + 1), (∀ s : k, algebraMap k KK s ∈ (O c).comap j) ∧ (O c).comap j ≠ ⊤ := fun c =>
    ⟨fun s => by
      rw [ValuationSubring.mem_comap, hk]
      exact ge_int_mem (q1 c).1.1 ((hι _).2 ⟨s, rfl⟩).isIntegral, fun e => (q1 c).1.2 (h.ne _ e)⟩
  refine ⟨⟨fun f s => (hfix _).2 (fun γ hγ => by rw [hk]; exact hγ _ ((hι _).2 ⟨s, rfl⟩)) f,
      fun z => (isOpen_stabilizer_fixedField_action hc hs h z).preimage continuous_subtype_val⟩,
    fun f => ⟨fun e => Subgroup.mem_bot.2 (Subtype.ext (kernelFixedField_action_faithful hc hs h e)),
      fun e => by rw [Subgroup.mem_bot.1 e, map_one]⟩,
    ⟨RatFunc k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      { i with commutes' := fun s => j.injective ((hi _).trans ((p1 s).trans (hk s).symm)) },
      fun z => ((hfix z).trans (p2 _)).trans ⟨fun ⟨f, e⟩ => ⟨f, j.injective ((hi f).trans e)⟩,
        fun ⟨f, e⟩ => ⟨f, (hi f).symm.trans (congrArg j e)⟩⟩, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩,
    fun c => ⟨(O c).comap j, hpl c⟩, fun c f => ?_, fun V => ?_⟩
  · rw [sup_bot_eq]
    exact (stabilizes_comap_iff_exists_ine hs h hF (O c) f).trans ((q1 c).2 f)
  obtain ⟨O', e⟩ := h.ext V.1
  have hK : ∀ s : K, algebraMap K Ω s ∈ O' := fun s => by
    obtain ⟨u, hu⟩ := (hι _).1 (isAlgebraic_algebraMap (A := Ω) s)
    rw [← hu, ← hk, ← ValuationSubring.mem_comap, e]
    exact V.2.1 u
  have hne : O' ≠ ⊤ := by
    rintro rfl
    exact V.2.2 (top_unique fun z _ => by rw [← e]; trivial)
  by_cases hq : AtI K O' ∨ ∃ c : Fin m, IsPlaceOverPoint K O' (algebraMap K Ω (y c))
  · obtain ⟨c, G, h1, h2⟩ := q2 O' hq
    refine Or.inl ⟨c, ⟨φ G, (hF G).2 h1⟩, fun z => ?_⟩
    rw [← e]
    show j z ∈ O c ↔ j (ac (φ G) z) ∈ O'
    rw [h.eqv]; exact h2 _
  refine Or.inr fun f hf => ?_
  obtain ⟨γ, h1, h2⟩ := (stabilizes_comap_iff_exists_ine hs h hF O' f).1 (by rw [e]; exact hf)
  obtain ⟨a, ha⟩ := (place_at_infinity_or_at_point hK hne).resolve_left fun h3 => hq (Or.inl h3)
  exact Subgroup.mem_bot.2 (Subtype.ext (h2.symm.trans
    (ho γ ⟨O', a, ha, fun c h3 => hq (Or.inr ⟨c, h3 ▸ ha⟩), h1⟩)))

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
