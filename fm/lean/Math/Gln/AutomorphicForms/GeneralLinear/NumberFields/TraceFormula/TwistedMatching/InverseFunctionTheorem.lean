import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.Roots

open Filter Topology
open scoped NNReal ContDiff

namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.NoTransfers (nrm)

section
variable {G G' : Type} [Group G] [Group G'] (e : G →* G') (τ : G' →* G')

theorem arch_nrm_conj (g p : G') (n : ℕ) : nrm τ (g⁻¹ * p * τ g) n = g⁻¹ * nrm τ p n * τ^[n] g := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => simp only [nrm, ih, map_mul, map_inv, Function.iterate_succ_apply']; group

theorem arch_nrm_fix {p : G'} (h : τ p = p) (n : ℕ) : nrm τ p n = p ^ n := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => simp only [nrm, ih, map_pow, h, pow_succ']

theorem arch_match (r : ℕ) (T : Set G) (C : Set G') (a : G' → ℝ≥0) (f : G → ℂ) (f' : G' → ℂ) (inj : Function.Injective e)
    (fx : ∀ g, τ g = g ↔ ∃ x, e x = g) (hr : ∀ g, τ^[r] g = g)
    (rt : ∀ t ∈ T, ∀ t' ∈ T, ∀ g, e t ^ r * g = g * e t' ^ r → e t * g = g * e t')
    (un : ∀ x x', ∀ c ∈ C, ∀ c' ∈ C, e x * c = e x' * c' → x = x') (sf : ∀ y, f y ≠ 0 → ∃ t ∈ T, y = t ^ r)
    (h1 : ∀ c ∈ C, ∀ t ∈ T, f' (c⁻¹ * e t * τ c) = a c • f (t ^ r)) (h2 : ∀ y, f' y ≠ 0 → ∃ c ∈ C, ∃ t ∈ T, y = c⁻¹ * e t * τ c) (γ : G) :
    TestFunctionsMatchAt e τ r (fun p => τ p = p) C a f f' γ := by
  have fe : ∀ x, τ (e x) = e x := fun x => (fx _).2 ⟨x, rfl⟩
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨g₀, t₀, ht₀, hγ⟩ : ∃ g₀, ∃ t₀ ∈ T, e γ = g₀ * e t₀ ^ r * g₀⁻¹ := by
    by_contra hn
    refine h0 ⟨fun x => by_contra fun hx => hn ?_, fun y hy => by_contra fun hx => hn ?_⟩
    · obtain ⟨t, ht, h⟩ := sf _ hx
      refine ⟨e x, t, ht, ?_⟩
      rw [← map_pow, ← h]; simp [mul_assoc]
    · obtain ⟨c, -, t, ht, rfl⟩ := h2 _ hx
      rw [arch_nrm_conj, arch_nrm_fix τ (fe t), hr] at hy
      obtain ⟨u, hu⟩ := isConj_iff.1 hy.symm
      exact ⟨u * c⁻¹, t, ht, by rw [← hu]; group⟩
  obtain ⟨p, hp⟩ : ∃ p, p = g₀ * e t₀ * g₀⁻¹ := ⟨_, rfl⟩
  have key : ∀ x, ∀ t ∈ T, x⁻¹ * e γ * x = e t ^ r → x⁻¹ * p * x = e t := fun x t ht h => by
    have := rt t₀ ht₀ t ht (g₀⁻¹ * x) (by rw [← h, hγ]; group)
    calc _ = (g₀⁻¹ * x)⁻¹ * (e t₀ * (g₀⁻¹ * x)) := by rw [hp]; group
      _ = _ := by rw [this]; group
  have τp : τ p = p := by
    have := key (τ g₀) t₀ ht₀ (by rw [← fe γ, hγ]; simp [fe, mul_assoc])
    conv_lhs => rw [hp]
    simp only [map_mul, map_inv, fe]
    rw [← this]; group
  have pr : p ^ r = e γ := by rw [hγ, hp, conj_pow]
  have back : ∀ g, f' (g⁻¹ * p * τ g) ≠ 0 → ∃ x, ∃ c ∈ C, g = e x * c ∧ ∃ t ∈ T, x⁻¹ * γ * x = t ^ r := fun g hg => by
    obtain ⟨c, hc, t, ht, h⟩ := h2 _ hg
    have e1 : (g * c⁻¹)⁻¹ * p * τ (g * c⁻¹) = e t := by
      calc _ = c * (g⁻¹ * p * τ g) * (τ c)⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [h]; group
    have e2 := congrArg (nrm τ · r) e1
    simp only [arch_nrm_conj, arch_nrm_fix τ (fe t), arch_nrm_fix τ τp, hr, pr] at e2
    obtain ⟨x, hx⟩ := (fx _).1 (mul_left_cancel (e1.trans (key _ t ht e2).symm))
    refine ⟨x, c, hc, by rw [hx]; group, t, ht, inj ?_⟩
    simp only [map_mul, map_inv, map_pow, hx, e2]
  refine ⟨p, τp, by rw [← pr]; exact Commute.self_pow p r, by rw [arch_nrm_fix τ τp, pr], fun x c hc => ?_, fun g hg => ?_⟩
  · by_cases h : ∃ t ∈ T, x⁻¹ * γ * x = t ^ r
    · obtain ⟨t, ht, h⟩ := h
      have := key (e x) t ht (by rw [← map_pow, ← h]; simp)
      rw [h, ← h1 c hc t ht, ← this]
      simp [fe, mul_assoc]
    · rw [show f (x⁻¹ * γ * x) = 0 from by_contra fun hx => h (sf _ hx), smul_zero]
      by_contra hg
      obtain ⟨x', c', hc', h', ht⟩ := back _ hg
      exact h (un x x' c hc c' hc' h' ▸ ht)
  · obtain ⟨x, c, hc, h, -⟩ := back g hg
    exact ⟨x, c, hc, h⟩
end

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_smooth_local_inverse_of_injective (f : V → V) (a : V) (L : V →L[ℝ] V) (hf : ContDiffAt ℝ ω f a) (hL : HasFDerivAt f L a) (inj : Function.Injective L) :
    ∃ Φ : OpenPartialHomeomorph V V, ⇑Φ = f ∧ a ∈ Φ.source ∧ ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm y := by
  have := FiniteDimensional.complete ℝ V
  let E : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have hE : HasFDerivAt f (E : V →L[ℝ] V) a := hL
  have h1 := (hf.to_localInverse hE (by simp)).eventually (by simp)
  obtain ⟨W, hW, oW, aW⟩ := eventually_nhds_iff.1 h1
  refine ⟨((hf.toOpenPartialHomeomorph f hE (by simp)).symm.restrOpen W oW).symm, rfl, ⟨hf.mem_toOpenPartialHomeomorph_source hE (by simp), ?_⟩,
    fun y hy => (hW y ?_).of_le le_top⟩
  · simpa [oW.interior_eq] using aW
  · simpa [oW.interior_eq] using hy.2

theorem arch_push (Φ : OpenPartialHomeomorph V V) (hΦ : ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm y) (K : Set V) (hK : IsCompact K) (sK : K ⊆ Φ.source)
    (G : V → ℂ) (hG : ContDiff ℝ ∞ G) (sG : ∀ z, G z ≠ 0 → z ∈ K) :
    ∃ F : V → ℂ, ContDiff ℝ ∞ F ∧ (∀ z ∈ K, F (Φ z) = G z) ∧ (∀ y, F y ≠ 0 → y ∈ Φ '' K) ∧ IsCompact (Φ '' K) := by
  have cK := hK.image_of_continuousOn (Φ.continuousOn.mono sK)
  have s : ∀ y, Φ.target.indicator (G ∘ Φ.symm) y ≠ 0 → y ∈ Φ '' K := fun y hy => by
    have h := Set.mem_of_indicator_ne_zero hy
    rw [Set.indicator_of_mem h] at hy
    exact ⟨_, sG _ hy, Φ.right_inv h⟩
  refine ⟨Φ.target.indicator (G ∘ Φ.symm), contDiff_iff_contDiffAt.2 fun y => ?_, fun z hz => ?_, s, cK⟩
  · by_cases h : y ∈ Φ.target
    · refine (hG.contDiffAt.comp y (hΦ y h)).congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_target.mem_nhds h] with x hx using Set.indicator_of_mem hx _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have : y ∈ (Φ '' K)ᶜ := fun ⟨z, hz, e⟩ => h (e ▸ Φ.map_source (sK hz))
      filter_upwards [cK.isClosed.isOpen_compl.mem_nhds this] with x hx using by_contra fun hn => hx (s x hn)
  · rw [Set.indicator_of_mem (Φ.map_source (sK hz)), Function.comp, Φ.left_inv (sK hz)]
end

end GeneralLinearForms.TwistedTrace
