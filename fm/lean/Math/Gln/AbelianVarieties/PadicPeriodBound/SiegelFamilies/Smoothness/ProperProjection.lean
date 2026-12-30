import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.PolynomialGrowth

open Filter Topology Asymptotics
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {E B W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem anti [FiniteDimensional ℂ E] (L : E →L[ℂ] B) (h : ∀ v, L v = 0 → v = 0) : ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ≤ K * ‖L v‖ := by
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith (L : E →ₗ[ℂ] B) (LinearMap.ker_eq_bot'.2 h)
  refine ⟨K, hK, fun v => ?_⟩
  simpa using hA.le_mul_dist v 0

theorem locInj [FiniteDimensional ℂ E] {f : E → B} {x : E} (hf : AnalyticAt ℂ f x) (h : ∀ v, fderiv ℂ f x v = 0 → v = 0) :
    ∃ U ∈ 𝓝 x, Set.InjOn f U := by
  obtain ⟨K, hK, hA⟩ := anti _ h
  have h1 := hf.hasStrictFDerivAt.isLittleO.def (c := 1 / (2 * K)) (by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, h2⟩ := mem_prod_self_iff.1 h1
  refine ⟨U, hU, fun y hy z hz e => ?_⟩
  have a : ‖f y - f z - fderiv ℂ f x (y - z)‖ ≤ 1 / (2 * K) * ‖y - z‖ := h2 (Set.mk_mem_prod hy hz)
  rw [e, sub_self, zero_sub, norm_neg] at a
  have b := (hA (y - z)).trans (mul_le_mul_of_nonneg_left a hK.le)
  have c : K * (1 / (2 * K) * ‖y - z‖) = ‖y - z‖ / 2 := by field_simp
  rw [c] at b
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

def Sec (N : Set E) (T : E →L[ℂ] B) (x : E) : Prop :=
  ∃ s : B → E, AnalyticAt ℂ s (T x) ∧ s (T x) = x ∧ ∀ᶠ η in 𝓝 (T x), s η ∈ N ∧ T (s η) = η

theorem sec_of [FiniteDimensional ℂ W] [FiniteDimensional ℂ B] {N : Set E} {T : E →L[ℂ] B} {Φ : W → E} {w : W}
    (hΦ : AnalyticAt ℂ Φ w) (h : ∀ v, T (fderiv ℂ Φ w v) = 0 → v = 0) (hr : Module.finrank ℂ W = Module.finrank ℂ B)
    (hN : ∀ᶠ u in 𝓝 w, Φ u ∈ N) : Sec N T (Φ w) := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℂ W
  haveI : CompleteSpace B := FiniteDimensional.complete ℂ B
  let L : W →L[ℂ] B := T.comp (fderiv ℂ Φ w)
  have hi : Function.Injective (L : W →ₗ[ℂ] B) := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 h)
  let e : W ≃L[ℂ] B := (LinearMap.linearEquivOfInjective (L : W →ₗ[ℂ] B) hi hr).toContinuousLinearEquiv
  have he : (e : W →L[ℂ] B) = L := by
    ext v
    rfl
  have h1 : ContDiffAt ℂ ⊤ (fun u => T (Φ u)) w := ((T.analyticAt _).comp hΦ).contDiffAt
  have h2 : HasFDerivAt (fun u => T (Φ u)) (e : W →L[ℂ] B) w := by
    rw [he]
    exact T.hasFDerivAt.comp w hΦ.differentiableAt.hasFDerivAt
  have h3 := (h1.to_localInverse h2 (by simp)).analyticAt
  have h4 := h1.localInverse_apply_image h2 (by simp)
  have h5 := (h1.hasStrictFDerivAt' h2 (by simp)).eventually_right_inverse
  refine ⟨fun η => Φ (h1.localInverse h2 (by simp) η), AnalyticAt.comp_of_eq hΦ h3 h4, congrArg Φ h4, Eventually.and ?_ h5⟩
  have h6 := h3.continuousAt.tendsto
  rw [h4] at h6
  exact h6.eventually hN

theorem eventually_forall_fibre_of_proper [FiniteDimensional ℂ E] {N : Set E} {T : E →L[ℂ] B} {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x ∈ N, ‖x‖ ≤ c * ‖T x‖) {η₀ : B} {p : E → Prop}
    (hp : ∀ x ∈ closure N, T x = η₀ → ∀ᶠ z in 𝓝 x, p z) : ∀ᶠ η in 𝓝 η₀, ∀ z ∈ N, T z = η → p z := by
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hK : IsCompact ((Metric.closedBall (0 : E) (c * (‖η₀‖ + 1)) ∩ closure N) ∩ (interior {z | p z})ᶜ) :=
    ((isCompact_closedBall _ _).inter_right isClosed_closure).inter_right isOpen_interior.isClosed_compl
  have h1 := (hK.image T.continuous).isClosed.isOpen_compl.mem_nhds (x := η₀) (by
    rintro ⟨x, ⟨⟨_, a⟩, b⟩, e⟩
    exact b (mem_interior_iff_mem_nhds.2 (hp x a e)))
  have h2 : ∀ᶠ η in 𝓝 η₀, ‖η‖ < ‖η₀‖ + 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [h1, h2] with η a b z hz e
  by_contra h
  refine a ⟨z, ⟨⟨?_, subset_closure hz⟩, fun i => h (interior_subset i)⟩, e⟩
  rw [mem_closedBall_zero_iff]
  exact (hb z hz).trans (mul_le_mul_of_nonneg_left (e ▸ b.le) hc)

theorem cover [FiniteDimensional ℂ E] {N : Set E} {T : E →L[ℂ] B} {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x ∈ N, ‖x‖ ≤ c * ‖T x‖) {η₀ : B}
    (F : Finset E) (hF : ∀ x ∈ closure N, T x = η₀ → x ∈ F) (h : ∀ x ∈ F, T x = η₀ ∧ Sec N T x ∧ ∃ U ∈ 𝓝 x, Set.InjOn T (N ∩ U)) :
    ∃ s : E → B → E, (∀ x ∈ F, AnalyticAt ℂ (s x) η₀) ∧ ∀ᶠ η in 𝓝 η₀,
      {z ∈ N | T z = η} = (fun x => s x η) '' F ∧ Set.InjOn (fun x => s x η) F := by
  have h' : ∀ x ∈ F, ∃ (s : B → E) (U : Set E), AnalyticAt ℂ s η₀ ∧ s η₀ = x ∧ U ∈ 𝓝 x ∧ Set.InjOn T (N ∩ U) ∧
      ∀ᶠ η in 𝓝 η₀, (s η ∈ N ∧ T (s η) = η) ∧ s η ∈ U := fun x hx => by
    obtain ⟨rfl, ⟨s, a, b, e⟩, U, hU, hi⟩ := h x hx
    refine ⟨s, U, a, b, hU, hi, e.and ?_⟩
    exact a.continuousAt.tendsto.eventually (by rw [b]; exact hU)
  choose! s U h1 h2 h3 h4 h5 using h'
  refine ⟨s, h1, ?_⟩
  have a := eventually_forall_fibre_of_proper hc hb (η₀ := η₀) (p := fun z => ∃ x ∈ F, z ∈ U x) fun x hx e => by
    filter_upwards [h3 x (hF x hx e)] with z hz
    exact ⟨x, hF x hx e, hz⟩
  have b := (eventually_all_finset F).2 h5
  have e : ∀ᶠ η in 𝓝 η₀, ∀ x ∈ F, ∀ y ∈ F, s x η = s y η → x = y := by
    refine (eventually_all_finset F).2 fun x hx => (eventually_all_finset F).2 fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ _ => hxy
    · have := ((h1 x hx).sub (h1 y hy)).continuousAt.eventually_ne (y := 0) (by
        simpa [h2 x hx, h2 y hy, sub_eq_zero] using hxy)
      exact this.mono fun η a b => absurd (sub_eq_zero.2 b) a
  filter_upwards [a, b, e] with η a b e
  refine ⟨?_, fun x hx y hy => e x hx y hy⟩
  ext z
  constructor
  · rintro ⟨hz, ez⟩
    obtain ⟨x, hx, hU⟩ := a z hz ez
    exact ⟨x, hx, h4 x hx ⟨(b x hx).1.1, (b x hx).2⟩ ⟨hz, hU⟩ ((b x hx).1.2.trans ez.symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact (b x hx).1

theorem prod_low {α : Type} (F : Finset α) {δ : ℕ} (hδ : F.card ≤ δ) {f : α → ℂ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ∀ x ∈ F, ε ≤ ‖f x‖) : ε ^ δ ≤ ‖∏ x ∈ F, f x‖ := by
  rw [norm_prod]
  refine (pow_le_pow_of_le_one h0 h1 hδ).trans ?_
  rw [← Finset.prod_const]
  gcongr with x hx
  exact h x hx

theorem prod_low' {α : Type} (F : Finset α) {δ : ℕ} (hδ : F.card ≤ δ) {f : α → ℂ} {ε ρ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (h2 : ρ ≤ 1)
    {U : Set α} (hU : ∀ x ∈ F, ∀ y ∈ F, x ∈ U → y ∈ U → x = y) (h : ∀ x ∈ F, (x ∈ U ∧ ρ ≤ ‖f x‖) ∨ ε ≤ ‖f x‖) :
    ρ * ε ^ δ ≤ ‖∏ x ∈ F, f x‖ := by
  classical
  by_cases e : ∃ x ∈ F, x ∈ U ∧ ρ ≤ ‖f x‖
  · obtain ⟨x, hx, a, b⟩ := e
    rw [← Finset.mul_prod_erase F f hx, norm_mul]
    refine mul_le_mul b (prod_low _ (Finset.card_erase_le.trans hδ) h0 h1 fun y hy => ?_) (pow_nonneg h0 _) (norm_nonneg _)
    obtain ⟨n, hy⟩ := Finset.mem_erase.1 hy
    exact (h y hy).resolve_left fun i => n (hU y hy x hx i.1 a)
  · refine (mul_le_of_le_one_left (pow_nonneg h0 _) h2).trans (prod_low _ hδ h0 h1 fun y hy => ?_)
    exact (h y hy).resolve_left fun i => e ⟨y, hy, i⟩

end MumfordTateTateForms.LG.LevelRing.E
