import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
open Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y

private theorem tendsto_div_zpow_zero_of_lt {f : ℂ → ℂ} {m n : ℤ} {l : ℂ} (hn : n < m)
    (h : Tendsto (fun w => f w / w ^ m) (𝓝[≠] 0) (𝓝 l)) :
    Tendsto (fun w => f w / w ^ n) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = n + ((k + 1 : ℕ) : ℤ) := ⟨(m - n - 1).toNat, by omega⟩
  have h1 : Tendsto (fun w : ℂ => w ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
    have := ((continuous_pow (k + 1)).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have h2 := h.mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw : w ≠ 0 := hw
  rw [zpow_add₀ hw, zpow_natCast]
  have := zpow_ne_zero n hw
  field_simp

private theorem asy_exponent_swap_le {I : Type} {a : ℂ → I → ℂ} {v : I → I → ℤ} (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (i j : I) :
    v j i ≤ v i j := by
  by_contra hc
  have hij : i ≠ j := by rintro rfl; exact hc le_rfl
  obtain ⟨l, hl, H⟩ := h i j hij
  obtain ⟨l', -, H'⟩ := h j i hij.symm
  have := (tendsto_div_zpow_zero_of_lt (not_le.1 hc) H').neg
  rw [neg_zero] at this
  exact hl (tendsto_nhds_unique H (this.congr fun w => by ring))

private theorem min_le_of_asy {I : Type} {a : ℂ → I → ℂ} {v : I → I → ℤ} (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : min (v i j) (v j k) ≤ v i k := by
  by_contra hc
  rw [not_le, lt_min_iff] at hc
  obtain ⟨l, hl, H⟩ := h i k hik
  obtain ⟨_, -, H1⟩ := h i j hij
  obtain ⟨_, -, H2⟩ := h j k hjk
  have := (tendsto_div_zpow_zero_of_lt hc.1 H1).add (tendsto_div_zpow_zero_of_lt hc.2 H2)
  rw [add_zero] at this
  exact hl (tendsto_nhds_unique H (this.congr fun w => by ring))

private theorem asy_eventually_mul_norm_sub_lt {I : Type} {a : ℂ → I → ℂ} {v : I → I → ℤ} (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (κ : ℝ)
    (i j k : I) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), i ≠ j → i ≠ k → v i k < v i j →
      κ * ‖a w i - a w j‖ < ‖a w i - a w k‖ := by
  by_cases hc : i ≠ j ∧ i ≠ k ∧ v i k < v i j
  · obtain ⟨hij, hik, hv⟩ := hc
    obtain ⟨l, hl, H⟩ := h i k hik
    obtain ⟨_, -, H1⟩ := h i j hij
    have h3 := ((tendsto_div_zpow_zero_of_lt hv H1).norm.const_mul κ).eventually_lt H.norm (by simpa using hl)
    filter_upwards [h3, self_mem_nhdsWithin] with w hw h0 _ _ _
    have h0 : w ≠ 0 := h0
    have hp : 0 < ‖w ^ v i k‖ := norm_pos_iff.2 (zpow_ne_zero _ h0)
    rw [norm_div, norm_div, ← mul_div_assoc] at hw
    exact (div_lt_div_iff_of_pos_right hp).1 hw
  · exact .of_forall fun w h1 h2 h3 => (hc ⟨h1, h2, h3⟩).elim

private theorem norm_sub_mul_le_half_of_div_close {D D' u c l : ℂ} (hu : u ≠ 0) (hc : ‖c‖ = 1)
    (h : ‖D / u - l‖ < ‖l‖ / 5) (h' : ‖D' / (u * c) - l‖ < ‖l‖ / 5) :
    ‖D' - D * c‖ ≤ ‖D‖ / 2 := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨x, rfl⟩ : ∃ x, D = x * u := ⟨D / u, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, D' = y * (u * c) := ⟨D' / (u * c), by field_simp⟩
  rw [mul_div_cancel_right₀ _ hu] at h
  rw [mul_div_cancel_right₀ _ (mul_ne_zero hu hc0)] at h'
  have e : y * (u * c) - x * u * c = ((y - l) - (x - l)) * u * c := by ring
  rw [e, norm_mul, norm_mul, norm_mul, hc, mul_one]
  have h1 := norm_sub_le (y - l) (x - l)
  have h2 := norm_sub_le x (x - l)
  rw [sub_sub_cancel] at h2
  have h3 : ‖y - l - (x - l)‖ ≤ ‖x‖ / 2 := by linarith
  have := mul_le_mul_of_nonneg_right h3 (norm_nonneg u)
  linarith

theorem arc2_of (h : AssemblyPremises) : ArcsWithBaseTurns := by
  intro I _ a v hA
  obtain ⟨κ, hκ⟩ := h.lib.p3.sep I
  obtain ⟨hO1, hO2⟩ := h.lib.p3.ord I
  obtain ⟨L, n, hL, hn, hm⟩ := hO2 v (fun i j => le_antisymm (asy_exponent_swap_le hA j i) (asy_exponent_swap_le hA i j))
    (min_le_of_asy hA)
  obtain ⟨o, ho⟩ := (hO1 L hL).1
  choose l hl H using hA
  have E1 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    asy_eventually_mul_norm_sub_lt (fun i j hij => ⟨l i j hij, hl i j hij, H i j hij⟩) κ i j k
  have E2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ i j (hij : i ≠ j),
      ‖(a w i - a w j) / w ^ v i j - l i j hij‖ < ‖l i j hij‖ / 5 :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij => by
      have := Metric.tendsto_nhds.1 (H i j hij) (‖l i j hij‖ / 5)
        (by have := norm_pos_iff.2 (hl i j hij); linarith)
      simpa only [dist_eq_norm] using this
  obtain ⟨ε, hε, E⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (E1.and E2))
  refine ⟨ε, hε, fun w b γ hw hwε hγ => ?_⟩
  have hb : b.1 = a w := by
    have := hγ 0
    rw [γ.source] at this
    simpa [unitCirclePoint₂] using this
  have Ew := E (y := w) (by simpa using hwε) hw
  obtain ⟨g, hg, hT, hP⟩ := hκ o L b hL ho (by
    intro A hA i hi j hj k hk
    have hik : i ≠ k := by rintro rfl; exact hk hi
    by_cases hij : i = j
    · subst hij
      rw [sub_self, norm_zero, mul_zero]
      exact norm_pos_iff.2 (sub_ne_zero.2 fun e => hik (b.2 e))
    · rw [hb]
      exact Ew.1 i j k hij hik ((hm A ⟨i, hi, j, hj, hij⟩
        (by rintro rfl; exact hk trivial)).1 hA i hi j hj hij k hk))
  refine ⟨o, L, g, ⟨hg, hL, ho⟩, ?_, hT, hm⟩
  rw [hP 1 n γ ?_]
  · simp [multiTwist]
  intro i j s
  by_cases hij : i = j
  · subst hij; simp
  have hc : ‖unitCirclePoint₂ s‖ = 1 := by
    have : unitCirclePoint₂ s = Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) := by
      unfold unitCirclePoint₂; congr 1; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hc0 : unitCirclePoint₂ s ≠ 0 := by intro e; simp [e] at hc
  have Es := E (y := w * unitCirclePoint₂ s) (by simpa [hc] using hwε) (mul_ne_zero hw hc0)
  rw [← hn i j hij, hγ, hb, mul_comm _ ((v i j : ℤ) : ℂ), Complex.exp_int_mul]
  have h2 := Es.2 i j hij
  rw [mul_zpow] at h2
  exact norm_sub_mul_le_half_of_div_close (c := unitCirclePoint₂ s ^ v i j) (zpow_ne_zero _ hw) (by rw [norm_zpow, hc, one_zpow]) (Ew.2 i j hij) h2

end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
