import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps

open Filter Topology
open scoped Classical NNReal Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace.TwistedNormGroupTheory
open GeneralLinearForms.NoTransfers (nrm)

section
variable {G' : Type} [Group G'] (τ : G' →* G')
lemma twistedNorm_twistedConj (a y : G') (n : ℕ) : nrm τ (a⁻¹ * y * τ a) n = a⁻¹ * nrm τ y n * τ^[n] a := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => simp only [nrm, ih, map_mul, map_inv, Function.iterate_succ_apply']; group
lemma nrm_fix {t : G'} (h : τ t = t) (n : ℕ) : nrm τ t n = t ^ n := by
  induction n with
  | zero => simp [nrm]
  | succ n ih => simp only [nrm, ih, map_pow, h, pow_succ']
lemma nrm_succ (y : G') (n : ℕ) : y * τ (nrm τ y n) = nrm τ y n * τ^[n] y := by
  induction n with
  | zero => simp [nrm]
  | succ n ih =>
    simp only [nrm, Function.iterate_succ_apply']
    conv_lhs => rw [ih]
    simp only [map_mul, mul_assoc]
lemma nrm_div {p y : G'} (h : τ p = y⁻¹ * p * y) (n : ℕ) : nrm τ (p⁻¹ * y) n = (p ^ n)⁻¹ * nrm τ y n := by
  induction n with
  | zero => simp [nrm]
  | succ n ih =>
    have : (y⁻¹ * p * y) ^ n = y⁻¹ * p ^ n * y := by simpa using conj_pow (a := y⁻¹) (b := p) (i := n)
    simp only [nrm, ih, map_mul, map_inv, map_pow, h, this, pow_succ]; group
lemma nrm_cont [TopologicalSpace G'] [IsTopologicalGroup G'] (h : Continuous τ) (n : ℕ) : Continuous fun y => nrm τ y n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_id.mul (h.comp ih)
end

variable {G G' : Type} [Group G] [Group G'] (e : G →* G') (τ : G' →* G') (r : ℕ)
def TwistedConjugateSet (B U : Set G') : Set G' := (fun q : G' × G' => q.1⁻¹ * q.2 * τ q.1) '' (U ×ˢ (B ∩ {t | τ t = t ∧ t ^ r ∈ U}))

lemma mt (B : Set G') (U : Subgroup G') (hr : ∀ x, τ^[r] x = x) (hf : ∀ x, τ x = x ↔ x ∈ Set.range e)
    (h1 : ∀ t ∈ B, ∀ t' ∈ B, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t') (h2 : ∀ u ∈ U, ∃ t ∈ B, τ t ∈ B ∧ t ^ r = u) (γ : G) :
    TestFunctionsMatchAt (M := ℂ) e τ r (· ∈ Set.univ) U 1 (ind ↑(U.comap e)) (ind (TwistedConjugateSet τ r B U)) γ := by
  have he : ∀ x, τ (e x) = e x := fun x => (hf _).2 ⟨x, rfl⟩
  have h3 : ∀ x, e x ∈ U → ∃ t ∈ B, τ t = t ∧ t ^ r = e x := fun x hx => by
    obtain ⟨t, ht, ht', h⟩ := h2 _ hx
    refine ⟨t, ht, ?_, h⟩
    simpa using h1 _ ht' _ ht 1 (by rw [← map_pow, h, he]; simp)
  by_cases h0 : M0 (M := ℂ) e τ r (ind ↑(U.comap e)) (ind (TwistedConjugateSet τ r B U)) γ
  · exact Or.inl h0
  obtain ⟨g, t, ht, hτ, hg⟩ : ∃ g, ∃ t ∈ B, τ t = t ∧ e γ = g * t ^ r * g⁻¹ := by
    by_contra hn
    refine h0 ⟨fun x => ?_, fun y hy => ?_⟩
    · refine Set.indicator_of_notMem (fun hx => hn ?_) _
      obtain ⟨t, ht, ht', h⟩ := h3 _ hx
      exact ⟨e x, t, ht, ht', by rw [h]; simp [mul_assoc]⟩
    · refine Set.indicator_of_notMem (fun hx => hn ?_) _
      obtain ⟨⟨s, t⟩, ⟨-, ht, ht', -⟩, rfl⟩ := hx
      obtain ⟨c, hc⟩ := isConj_iff.1 hy
      simp only at hc ht ht'
      rw [twistedNorm_twistedConj, hr, nrm_fix τ ht'] at hc
      refine ⟨c⁻¹ * s⁻¹, t, ht, ht', ?_⟩
      calc e γ = c⁻¹ * (c * e γ * c⁻¹) * c := by group
        _ = _ := by rw [hc]; group
  have key : ∀ x, ∀ t' ∈ B, x⁻¹ * e γ * x = t' ^ r → x⁻¹ * (g * t * g⁻¹) * x = t' := fun x t' ht' h => by
    have := h1 t ht t' ht' (g⁻¹ * x) (by rw [← h, hg]; group)
    calc _ = x⁻¹ * g * (t * (g⁻¹ * x)) := by group
      _ = _ := by rw [this]; group
  have hp : τ (g * t * g⁻¹) = g * t * g⁻¹ := by
    have := key (τ g) t ht (by rw [← he, hg]; simp [hτ, mul_assoc])
    simp only [map_mul, map_inv, hτ]
    conv_lhs => rw [← this]
    group
  have hpr : (g * t * g⁻¹) ^ r = e γ := by rw [conj_pow, hg]
  generalize g * t * g⁻¹ = p at key hp hpr
  have cv : ∀ y, y⁻¹ * p * τ y ∈ TwistedConjugateSet τ r B U → ∃ x, ∃ s ∈ U, y = e x * s ∧ (e x)⁻¹ * e γ * e x ∈ U := by
    rintro y ⟨⟨s, t⟩, ⟨hs, ht, ht', hu⟩, h⟩
    simp only at hs ht ht' hu h
    have a1 : (y * s⁻¹)⁻¹ * p * τ (y * s⁻¹) = t := by
      calc _ = s * (y⁻¹ * p * τ y) * (τ s)⁻¹ := by simp only [map_mul, map_inv]; group
        _ = _ := by rw [← h]; group
    have a2 : (y * s⁻¹)⁻¹ * e γ * (y * s⁻¹) = t ^ r := by rw [← nrm_fix τ ht', ← a1, twistedNorm_twistedConj, hr, nrm_fix τ hp, hpr]
    obtain ⟨x, hx⟩ := (hf _).1 (mul_left_cancel (a1.trans (key _ _ ht a2).symm))
    exact ⟨x, s, hs, by rw [hx]; group, by rw [hx, a2]; exact hu⟩
  refine Or.inr ⟨p, trivial, hpr ▸ Commute.self_pow p r, by rw [nrm_fix τ hp, hpr], fun x c hc => ?_, fun y hy => ?_⟩
  · have : (e x * c)⁻¹ * p * τ (e x * c) ∈ TwistedConjugateSet τ r B U ↔ x⁻¹ * γ * x ∈ (U.comap e : Set G) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x', s, hs, h, hu⟩ := cv _ h
        have hx : e x = e x' * (s * c⁻¹) := by rw [← mul_assoc, ← h]; group
        have hm := U.mul_mem hs (U.inv_mem hc)
        have := U.mul_mem (U.mul_mem (U.inv_mem hm) hu) hm
        show e _ ∈ U
        simp only [map_mul, map_inv, hx]
        convert this using 1; group
      · obtain ⟨t, ht, ht', h'⟩ := h3 _ h
        refine ⟨(c, t), ⟨hc, ht, ht', by show t ^ r ∈ U; rw [h']; exact h⟩, ?_⟩
        simp only [map_mul, he]
        rw [← key (e x) t ht (by rw [h']; simp)]; group
    simp only [ind, Set.indicator_apply, this, Pi.one_apply, one_smul]
  · obtain ⟨x, s, hs, h, -⟩ := cv y (Set.mem_of_indicator_ne_zero hy)
    exact ⟨x, s, hs, h⟩

variable [TopologicalSpace G] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
lemma isOpen_twistedConjugateSet (B U : Subgroup G') (hc : Continuous τ) (hr : ∀ x, τ^[r] x = x) (hB : IsOpen (B : Set G')) (hU : IsOpen (U : Set G')) (hle : U ≤ B)
    (h1 : ∀ t ∈ B, ∀ t' ∈ B, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t') (h2 : ∀ t ∈ B, 𝓝 (t ^ r) ≤ map (· ^ r) (𝓝 t))
    (h3 : ∀ᶠ z in 𝓝 1, nrm τ z r = 1 → ∃ w ∈ U, z * τ w = w) : IsOpen (TwistedConjugateSet τ r B U) := by
  have main : ∀ t ∈ B, τ t = t → t ^ r ∈ U → TwistedConjugateSet τ r B U ∈ 𝓝 t := fun t ht ht' hu => by
    have c1 : Tendsto (fun q : G' × G' => q.1⁻¹ * q.2) (𝓝 t ×ˢ 𝓝 t) (𝓝 1) := by
      simpa using (tendsto_fst (f := 𝓝 t) (g := 𝓝 t)).inv.mul tendsto_snd
    obtain ⟨P, hP, Y, hY, hPY⟩ := eventually_prod_iff.1 (c1.eventually h3)
    have c2 : {p | P p ∧ p ∈ B ∧ τ p ∈ B ∧ p ^ r ∈ U} ∈ 𝓝 t := hP.and ((hB.eventually_mem ht).and
      (((hB.preimage hc).eventually_mem (by show τ t ∈ B; rwa [ht'])).and ((hU.preimage (continuous_pow r)).eventually_mem hu)))
    have c3 := h2 t ht (image_mem_map c2)
    rw [← nrm_fix τ ht'] at c3
    filter_upwards [hY, (nrm_cont τ hc r).continuousAt.preimage_mem_nhds c3]
    rintro y hy ⟨p, ⟨hp, hpB, hpB', hpU⟩, hn⟩
    simp only at hn
    have a1 : τ p = y⁻¹ * p * y := by
      rw [mul_assoc, h1 p hpB _ hpB' y (by rw [← map_pow, hn, nrm_succ, hr])]; group
    obtain ⟨w, hw, h⟩ := hPY hp hy (by simp only; rw [nrm_div τ a1, hn]; group)
    simp only at h
    have a2 : τ w = y⁻¹ * p * w := by
      conv_rhs => rw [← h]
      group
    refine ⟨(w⁻¹, w⁻¹ * p * w), ⟨U.inv_mem hw, B.mul_mem (B.mul_mem (B.inv_mem (hle hw)) hpB) (hle hw), ?_, ?_⟩, ?_⟩
    · simp only [map_mul, map_inv, a1, a2]; group
    · have : (w⁻¹ * p * w) ^ r = w⁻¹ * p ^ r * w := by simpa using conj_pow (a := w⁻¹) (b := p) (i := r)
      show _ ∈ U
      rw [this]; exact U.mul_mem (U.mul_mem (U.inv_mem hw) hpU) hw
    · simp only [map_inv, a2]; group
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht, ht', hu⟩, rfl⟩
  have c : Continuous fun y => s * y * (τ s)⁻¹ := by fun_prop
  have := c.continuousAt.preimage_mem_nhds (x := s⁻¹ * t * τ s) (t := TwistedConjugateSet τ r B U) (by convert main t ht ht' hu using 2; group)
  filter_upwards [this]
  rintro y ⟨⟨s', t'⟩, ⟨hs', h⟩, hy⟩
  refine ⟨(s' * s, t'), ⟨U.mul_mem hs' hs, h⟩, ?_⟩
  simp only at hy
  calc _ = s⁻¹ * (s'⁻¹ * t' * τ s') * τ s := by simp only [map_mul]; group
    _ = _ := by rw [hy]; group

theorem grp (hc : Continuous τ) (he : IsEmbedding e) (hr : ∀ x, τ^[r] x = x) (hf : ∀ x, τ x = x ↔ x ∈ Set.range e)
    (h0 : ∀ W ∈ 𝓝 (1 : G'), ∃ U : Subgroup G', ↑U ⊆ W ∧ IsCompact (U : Set G') ∧ IsOpen (U : Set G'))
    (h1 : ∃ B ∈ 𝓝 (1 : G'), ∀ t ∈ B, ∀ t' ∈ B, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t') (h2 : ∀ᶠ t in 𝓝 (1 : G'), 𝓝 (t ^ r) ≤ map (· ^ r) (𝓝 t))
    (h3 : ∀ W ∈ 𝓝 1, ∀ᶠ z in 𝓝 1, nrm τ z r = 1 → ∃ w ∈ W, z * τ w = w) : ∀ V ∈ 𝓝 (1 : G), ∃ (U : Subgroup G) (C Ω : Set G'), ↑U ⊆ V ∧ IsCompact (U : Set G) ∧
    IsOpen (U : Set G) ∧ IsCompact Ω ∧ IsOpen Ω ∧ Cell e C 1 ∧ ∀ γ, TestFunctionsMatchAt (M := ℂ) e τ r (· ∈ Set.univ) C 1 (ind ↑U) (ind Ω) γ := by
  intro V hV
  obtain ⟨B₁, hB₁, h1⟩ := h1
  obtain ⟨B, hB, hBc, hBo⟩ := h0 _ (inter_mem hB₁ h2)
  have hfc : IsClosed {x | τ x = x} := isClosed_eq hc continuous_id
  have hce : IsClosedEmbedding e := ⟨he, by convert hfc using 1; ext x; exact (hf x).symm⟩
  rw [he.nhds_eq_comap, map_one] at hV
  obtain ⟨V', hV', hVV⟩ := hV
  have c2 : {p | p ∈ B ∧ τ p ∈ B} ∈ 𝓝 (1 : G') := (hBo.eventually_mem B.one_mem).and ((hBo.preimage hc).eventually_mem (by simp))
  have c3 := h2.self_of_nhds (image_mem_map c2)
  rw [one_pow] at c3
  obtain ⟨U, hU, hUc, hUo⟩ := h0 _ (inter_mem hV' (inter_mem c3 (hBo.mem_nhds B.one_mem)))
  have h1' : ∀ t ∈ B, ∀ t' ∈ B, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t' := fun t ht t' ht' => h1 t (hB ht).1 t' (hB ht').1
  refine ⟨U.comap e, U, TwistedConjugateSet τ r B U, fun x hx => hVV (hU hx).1, hce.isCompact_preimage hUc, hUo.preimage he.continuous, ?_,
    isOpen_twistedConjugateSet τ r B U hc hr hBo hUo (fun x hx => (hU hx).2.2) h1' (fun t ht => (hB ht).2) (h3 _ (hUo.mem_nhds U.one_mem)), ?_, mt e τ r B U hr hf h1' fun u hu => ?_⟩
  · exact (hUc.prod (hBc.inter_right (hfc.inter (hUc.isClosed.preimage (continuous_pow r))))).image (by fun_prop)
  · refine ⟨U.one_mem, hUc, fun x c hc c' hc' h => ?_, fun _ _ _ => rfl, continuousOn_const, one_ne_zero, mem_of_superset (hUo.mem_nhds U.one_mem) fun x hx => ⟨1, ⟨1, map_one e⟩, x, hx, one_mul x⟩⟩
    exact U.mul_mem ((U.mul_mem_cancel_right hc).1 h) hc'
  · obtain ⟨t, ⟨a, b⟩, h⟩ := (hU hu).2.1
    exact ⟨t, a, b, h⟩

end GeneralLinearForms.TwistedTrace.TwistedNormGroupTheory
