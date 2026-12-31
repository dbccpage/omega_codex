import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem hc_apply_eq_zero_of_conj_eq (sh : ShrinkingClaim) (pu : NoWeightTwoQuotient) {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g n P E) (p2 : p ≠ 2) (lx : LocalExtensionCondition X) (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P) (y : O) (hy : y = z (ofAdd 1))
    (hz : ∀ᶠ e in 𝓝 1, ∃ q, e * X.j y * e⁻¹ = X.j (q * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹)) (l) (hl : l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}) : l y = 0 := by
  by_contra ly
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨N, oN, hN⟩ := exists_isOpen_normalizer_of_layer X.j X.inj (fun e q => (X.ex _).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])) O
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Subgroup N, ∀ e, e ∈ Δ ↔ ∃ x : O, X.j x = e.1 :=
    ⟨(O.toSubgroup.map X.j.toMonoidHom).subgroupOf N, fun e => ⟨fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩, fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩⟩⟩
  have nΔ : Δ.Normal := ⟨fun d hd e => by
    obtain ⟨x, k⟩ := (hΔ d).1 hd
    obtain ⟨x', k'⟩ := (hN e).1 e.2 x
    exact (hΔ _).2 ⟨x', by rw [k', k]; rfl⟩⟩
  have cΔ : IsClosed (Δ : Set N) := by
    rw [show (Δ : Set N) = Subtype.val ⁻¹' (X.j '' (O : Set P)) from Set.ext fun e => (hΔ e).trans ⟨fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩, fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩⟩]
    exact (O.isClosed.isCompact.image X.j.continuous).isClosed.preimage continuous_subtype_val
  have pN : Pf N := SO.V.profinite_of_isClosed₃ (Subgroup.isClosed_of_isOpen N oN)
  have pQ : Pf (N ⧸ Δ) := SO.V.profinite_quo Δ cΔ
  obtain ⟨η, hη⟩ := exists_normalizer_quotient_action_on_layer_maps X O N hN Δ hΔ
  obtain ⟨π', hπ⟩ : ∃ π' : N ⧸ Δ →* (Ω ≃ₐ[K] Ω), ∀ e : N, π' e = X.π e :=
    ⟨QuotientGroup.lift Δ (X.π.toMonoidHom.comp N.subtype) fun d hd => ((hΔ d).1 hd).elim fun x k => (X.ex _).2 ⟨x, k⟩, fun _ => rfl⟩
  have cπ : Continuous π' := (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.2 (by
    rw [show π' ∘ QuotientGroup.mk = fun e : N => X.π e from funext hπ]
    exact X.π.continuous.comp continuous_subtype_val)
  have oπ : IsOpen (π'.range : Set (Ω ≃ₐ[K] Ω)) := by
    rw [show (π'.range : Set (Ω ≃ₐ[K] Ω)) = X.π '' (N : Set E) from Set.ext fun s => ⟨by
      rintro ⟨γ, rfl⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective γ
      exact ⟨e, e.2, (hπ e).symm⟩, fun ⟨e, m, k⟩ => ⟨((⟨e, m⟩ : N) : N ⧸ Δ), (hπ _).trans k⟩⟩]
    exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := X.π) (X.π.continuous.isClosedMap.isQuotientMap X.π.continuous X.surj)).isOpenMap _ oN
  have hH : ((Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}) : Submodule ℂ_[p] (O → ℂ_[p])) : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S} :=
    Set.Subset.antisymm (fun l m => AbsoluteGenusZero.mem_hc_of_mem_span ⟨l, m⟩) Submodule.subset_span
  obtain ⟨Ω', _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, h1, h2, -, ee, e0, rg⟩, inj⟩ := lx O N Δ _ (fun γ => π' γ) η hN hΔ hH (fun e => congrArg DFunLike.coe (hπ e)) hη (fun c => ly (by
    have : l ∈ (⊥ : Submodule ℂ_[p] (O → ℂ_[p])) := c ▸ Submodule.subset_span hl
    rw [(Submodule.mem_bot _).1 this]
    rfl))
  obtain ⟨L, i, hL, hA⟩ := exists_functional_through_spanning_map ε ee e0 T rg inj ((LinearMap.proj (R := ℂ_[p]) (φ := fun _ : O => ℂ_[p]) y).comp (Submodule.subtype _))
  have zO : ∀ t, z (ofAdd t) ∈ O := fun t => PadicInt.denseRange_natCast.induction_on t (O.isClosed.preimage (z.continuous.comp continuous_ofAdd)) fun k => by
    show z (ofAdd (k : ℤ_[p])) ∈ O
    rw [← nsmul_one, ofAdd_nsmul, map_pow, ← hy]
    exact pow_mem y.2 k
  have nb := (continuous_inv.tendsto' 1 1 inv_one).eventually (eventually_conjugator_mem_layer X sh z O (by simpa only [hy] using hz))
  have im := (QuotientGroup.isOpenMap_coe (N := Δ)).image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : N)) nb)
  have L0 : L = 0 := pu p K Ω Ω' (N ⧸ Δ) r C π' σ a ρ L p2 cπ oπ h1 (fun e => (h2 e).1) (by
    refine mem_of_superset im ?_
    rintro _ ⟨e, ⟨q, mq, k⟩, rfl⟩ v
    obtain ⟨w, a1, a2⟩ := hA (ρ e) (η e) (h2 e).2.1 (fun i => (h2 e).2.2 (T i) ⟨i, rfl⟩) v
    rw [a1, a2]
    have lin := additive_map_linear_on_one_parameter_group (z.toMonoidHom.codRestrict O.toSubgroup fun t => zO (toAdd t)) (z.continuous.subtype_mk _) (AbsoluteGenusZero.mem_hc_of_mem_span w).1 (AbsoluteGenusZero.mem_hc_of_mem_span w).2.1 (cy p K Ω (X.π e.1⁻¹) : ℤ_[p])
    have cl := AbsoluteGenusZero.hc_apply_conj (AbsoluteGenusZero.mem_hc_of_mem_span w) ⟨q, mq⟩ (z.toMonoidHom.codRestrict O.toSubgroup (fun t => zO (toAdd t)) (ofAdd (cy p K Ω (X.π e.1⁻¹) : ℤ_[p])))
    have ev := hη e w (⟨q, mq⟩ * z.toMonoidHom.codRestrict O.toSubgroup (fun t => zO (toAdd t)) (ofAdd (cy p K Ω (X.π e.1⁻¹) : ℤ_[p])) * ⟨q, mq⟩⁻¹) y (by
      rw [show X.j ((⟨q, mq⟩ * z.toMonoidHom.codRestrict O.toSubgroup (fun t => zO (toAdd t)) (ofAdd (cy p K Ω (X.π e.1⁻¹) : ℤ_[p])) * ⟨q, mq⟩⁻¹ : O) : P) = _ from k.symm, hy]
      group)
    rw [show z.toMonoidHom.codRestrict O.toSubgroup (fun t => zO (toAdd t)) (ofAdd 1) = y from Subtype.ext hy.symm] at lin
    show algebraMap ℚ_[p] ℂ_[p] _ * (η e w).1 y = w.1 y
    rw [ev, cl, lin, hπ, ← mul_assoc, ← map_mul, ← PadicInt.coe_mul, map_inv, map_inv, Units.mul_inv]
    simp)
  have := hL ⟨l, Submodule.subset_span hl⟩
  rw [L0] at this
  exact ly this.symm
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
