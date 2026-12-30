import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Basic
section
open MeasureTheory Filter Topology Metric
noncomputable section
namespace EisensteinContinuation
theorem two_schwarz {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hd : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R)
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ ball c R) :
    ‖dslope f c z‖ ≤ 2 * M / R ∧ ‖dslope f c z - dslope f c c‖ ≤ 4 * M / R / R * ‖z - c‖ := by
  have h1 : ∀ z ∈ ball c R, ‖dslope f c z‖ ≤ 2 * M / R := fun z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hd (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (f w) (f c), hM w hw, hM c (mem_ball_self hR)]) hz
  refine ⟨h1 z hz, ?_⟩
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 4 * M / R)
    ((Complex.differentiableOn_dslope (ball_mem_nhds c hR)).2 hd) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      have e : 4 * M / R = 2 * M / R + 2 * M / R := by ring
      linarith [norm_sub_le (dslope f c w) (dslope f c c), h1 w hw, h1 c (mem_ball_self hR)]) hz
  rwa [dist_eq_norm, dist_eq_norm] at this
theorem stHol : StHol := by
  intro X d hb E _ _ r ℓ hl ⟨C, hC⟩ S G B hS hd hG s₀ hs₀
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.1 hS s₀ hs₀
  set g : ℂ → X → ℂ := fun s x => dslope (fun s => G s x) s₀ s with hg
  have key := fun x s (hs : s ∈ ball s₀ R) => two_schwarz ((hd x).mono hRS) hR
    (fun z hz => (hG z (hRS hz)).2 x) hs
  have b1 : ∀ s ∈ ball s₀ R, d.Bd r (2 * B / R) (g s) := fun s hs x =>
    (key x s hs).1.trans (le_of_eq (by ring))
  have b2 : ∀ s ∈ ball s₀ R, d.Bd r (4 * B / R / R * ‖s - s₀‖) (g s - g s₀) := fun s hs x =>
    (key x s hs).2.trans (le_of_eq (by ring))
  have e1 : ∀ s, G s = G s₀ + (s - s₀) • g s := fun s => by
    funext x
    have := sub_smul_dslope (fun s => G s x) s₀ s
    simp only [Pi.add_apply, Pi.smul_apply, hg, this]; ring
  have m1 : ∀ s ∈ ball s₀ R, s ≠ s₀ → g s ∈ d.𝒞 := fun s hs hne => by
    have : g s = (s - s₀)⁻¹ • (G s - G s₀) := by
      rw [e1 s, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    rw [this]; exact d.𝒞.smul_mem _ (d.𝒞.sub_mem (hG s (hRS hs)).1 (hG s₀ hs₀).1)
  have ev : ∀ᶠ s in 𝓝[≠] s₀, s ∈ ball s₀ R ∧ s ≠ s₀ :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s₀ hR)) self_mem_nhdsWithin
  have lim : ∀ K : ℝ, Tendsto (fun s : ℂ => K * ‖s - s₀‖) (𝓝[≠] s₀) (𝓝 0) := fun K => by
    have : Continuous fun s : ℂ => K * ‖s - s₀‖ := by fun_prop
    simpa using (this.tendsto s₀).mono_left nhdsWithin_le_nhds
  have m0 : g s₀ ∈ d.𝒞 := hb.closed _ r fun δ hδ => by
    obtain ⟨s, hs, h2⟩ := (ev.and ((lim (4 * B / R / R)).eventually_lt_const hδ)).exists
    refine ⟨g s, m1 s hs.1 hs.2, fun x => ?_⟩
    have := ((b2 s hs.1).mono hb le_rfl h2.le) x
    rwa [Pi.sub_apply, norm_sub_rev] at this
  refine (HasDerivAt.differentiableAt (f' := ℓ (g s₀)) ?_).differentiableWithinAt
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (lim (C * (4 * B / R / R)))
  filter_upwards [ev] with s hs
  have a1 := hl _ (hG s₀ hs₀).1 _ (m1 s hs.1 hs.2) _ _ (hG s₀ hs₀).2 (b1 s hs.1) (s - s₀)
  have mm := d.𝒞.sub_mem (m1 s hs.1 hs.2) m0
  have a2 := hl _ m0 _ mm _ _ (b1 s₀ (mem_ball_self hR)) (b2 s hs.1) 1
  rw [← e1 s] at a1
  rw [one_smul, one_smul, add_sub_cancel] at a2
  rw [slope_def_module, a1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hs.2), one_smul,
    a2, add_sub_cancel_left, mul_assoc]
  exact hC _ mm _ (b2 s hs.1)
theorem term_le {X : Type} {d : Data X} (hf : d.Facts) {w : X → ℂ} {B x₁ x₂ : ℝ} {b : ℝ → ℂ}
    (hw : ∀ x, ‖w x‖ ≤ B * Real.exp (d.ρ * d.H x))
    (hb : ∀ t, ‖b t‖ ≤ Real.exp (x₁ * t) + Real.exp (x₂ * t)) (γ : d.Γ) (x : X) :
    ‖d.e γ * d.mulHeightFunction b w (d.act γ x)‖ ≤ B * (Real.exp ((x₁ + d.ρ) * d.H (d.act γ x)) +
      Real.exp ((x₂ + d.ρ) * d.H (d.act γ x))) := by
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hf.basic.e_norm γ)).trans ?_
  rw [Data.mulHeightFunction, norm_mul]
  refine (mul_le_mul (hb _) (hw _) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  simp only [add_mul, Real.exp_add]; ring
theorem godement_summable_and_tsum_le {X : Type} {d : Data X} (hf : d.Facts) {x₁ : ℝ} (h : d.ρ < x₁) : ∃ B r : ℝ, ∀ g,
    Summable (fun γ => Real.exp ((x₁ + d.ρ) * d.H (d.act γ g))) ∧
    ∑' γ, Real.exp ((x₁ + d.ρ) * d.H (d.act γ g)) ≤ B * d.nrm g ^ r := by
  obtain ⟨B, r, hB⟩ := hf.god x₁ h
  exact ⟨B, r, fun g => ⟨summable_of_sum_le (fun _ => (Real.exp_pos _).le) (hB g),
    Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) (hB g)⟩⟩
theorem stA : EisensteinConvergence := by
  intro X d hf w hw s hs x
  obtain ⟨B, hB⟩ := hf.sec.bd w hw
  obtain ⟨_, _, h⟩ := godement_summable_and_tsum_le hf hs
  refine Summable.of_norm_bounded (((h x).1.add (h x).1).mul_left B) fun γ => ?_
  refine term_le hf hB (fun t => ?_) γ x
  simp [Complex.norm_exp, (Real.exp_pos _).le]
theorem stEis : StEis := by
  intro X d hf x₁ h₁ x₂ h₂
  obtain ⟨B₁, r₁, g₁⟩ := godement_summable_and_tsum_le hf h₁
  obtain ⟨B₂, r₂, g₂⟩ := godement_summable_and_tsum_le hf h₂
  refine ⟨max r₁ r₂, fun w hw S b hS hd hb => ?_⟩
  obtain ⟨B, hB⟩ := hf.sec.bd w hw
  have sm := fun x => ((g₁ x).1.add (g₂ x).1).mul_left B
  refine ⟨fun x => Complex.differentiableOn_tsum_of_summable_norm (sm x) (fun γ => ?_) hS
    fun γ s hs => term_le hf hB (hb s hs) γ x, B * (|B₁| + |B₂|), fun s hs x => ?_⟩
  · exact ((hd _).mul_const _).const_mul _
  · have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB x)) (Real.exp_pos _)
    refine (tsum_of_norm_bounded (sm x).hasSum fun γ => term_le hf hB (hb s hs) γ x).trans ?_
    rw [tsum_mul_left, (g₁ x).1.tsum_add (g₂ x).1, mul_assoc, add_mul]
    have n := hf.basic.nrm_ge x
    refine mul_le_mul_of_nonneg_left (add_le_add ((g₁ x).2.trans ?_) ((g₂ x).2.trans ?_)) hB0
    · exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le n (le_max_left _ _))
        (hf.basic.npos x _).le (abs_nonneg _)
    · exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le n (le_max_right _ _))
        (hf.basic.npos x _).le (abs_nonneg _)
theorem decay {X : Type} {d : Data X} (hf : d.Facts) (h : d.ℋ) (r T M : ℝ) (hM : 0 ≤ M) : ∃ C, ∀ x, ∃ y,
    (∀ φ ∈ d.𝒞, ‖φ y‖ = ‖φ x‖) ∧ ((∀ φ, d.InWeightedL2 r φ → ‖d.R h φ y‖ ≤ C * d.nrm x ^ (-M) * d.weightedL2Norm r φ) ∨
    ∃ j, (j = d.p → T < d.H y) ∧ ∀ φ, d.InWeightedL2 r φ →
      ‖d.R h φ y - d.constantTerm₂ j (d.R h φ) y‖ ≤ C * d.nrm x ^ (-M) * d.weightedL2Norm r φ) := by
  obtain ⟨t, ht, hpos⟩ := hf.sieg.pos
  obtain ⟨C, c, hc, hn⟩ := hf.sieg.nrm
  obtain ⟨a₀, htop⟩ := hf.sieg.top T
  obtain ⟨C₁, r', hpt⟩ := hf.hecke.pt h r
  obtain ⟨C₂, hD⟩ := hf.decay h r (c * M)
  refine ⟨max (|C₁| * (|C| * |a₀| ^ c) ^ (|r'| + M)) (|C₂| * |C| ^ M), fun x => ?_⟩
  obtain ⟨y, j, a, hs, hy, hφ⟩ := hf.sieg.cover x
  have ha : 0 < a := ht.trans_le (hpos y j a hs)
  have n1 := hf.basic.nrm_ge x
  have n0 : 0 < d.nrm x := one_pos.trans_le n1
  have hle : d.nrm x ≤ |C| * a ^ c := hy ▸ (hn y j a hs).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ha.le _))
  refine ⟨y, hφ, ?_⟩
  by_cases hab : a₀ < a
  · refine Or.inr ⟨j, fun e => htop y a (e ▸ hs) hab, fun φ hφE => (hD φ hφE y j a hs).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (Data.nE_nonneg _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg n0.le _))
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg ha.le _) (abs_nonneg _)
    have := Real.rpow_le_rpow n0.le hle hM
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le] at this
    rw [Real.rpow_neg ha.le, Real.rpow_neg n0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos n0 _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos ha _), mul_comm]
    exact this
  · refine Or.inl fun φ hφE => (hpt φ hφE y).trans ?_
    rw [hy, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Data.nE_nonneg _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg n0.le _))
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg n0.le _) (abs_nonneg _)
    have h2 : d.nrm x ≤ |C| * |a₀| ^ c := hle.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le ((not_lt.1 hab).trans (le_abs_self _)) hc.le) (abs_nonneg _))
    rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos n0 _), ← Real.rpow_add n0]
    exact (Real.rpow_le_rpow_of_exponent_le n1 (by linarith [le_abs_self r'])).trans
      (Real.rpow_le_rpow n0.le h2 (by positivity))
theorem rapid {X : Type} {d : Data X} (hf : d.Facts) (h : d.ℋ) (r T M : ℝ) (hM : 0 ≤ M) : ∃ C, ∀ φ,
    d.InWeightedL2 r φ → (∀ j ≠ d.p, d.constantTerm₂ j (d.R h φ) = 0) → (∀ y, T < d.H y → d.constantTerm₂ d.p (d.R h φ) y = 0) →
    d.Bd (-M) (C * d.weightedL2Norm r φ) (d.R h φ) := by
  obtain ⟨C, hC⟩ := decay hf h r T M hM
  refine ⟨C, fun φ hφ hQ hP x => ?_⟩
  obtain ⟨y, hy, h1 | ⟨j, hj, h1⟩⟩ := hC x
  · rw [← hy _ (hf.hecke.mem_C h φ hφ.1), mul_right_comm]; exact h1 φ hφ
  · have : d.constantTerm₂ j (d.R h φ) y = 0 := by
      by_cases e : j = d.p
      · exact e ▸ hP y (hj e)
      · rw [hQ j e]; rfl
    have h2 := h1 φ hφ
    rw [this, sub_zero] at h2
    rw [← hy _ (hf.hecke.mem_C h φ hφ.1), mul_right_comm]; exact h2
theorem constantTermVanishingCriterion_holds : ConstantTermVanishingCriterion := by
  intro X d hf s hs w hw h r χ hχ hQ hP hc
  have mem := hf.hecke.mem_C h χ hχ.1
  obtain ⟨B, hB⟩ := hf.sec.bd w hw
  obtain ⟨C, hC⟩ := decay hf h r 0 0 le_rfl
  have bd : ∀ x, ‖d.R h χ x‖ ≤ |C * d.weightedL2Norm r χ| + |B| := fun x => by
    obtain ⟨y, hy, h1 | ⟨j, hj, h1⟩⟩ := hC x
    · have := h1 χ hχ
      rw [neg_zero, Real.rpow_zero, mul_one, hy _ mem] at this
      linarith [le_abs_self (C * d.weightedL2Norm r χ), abs_nonneg B]
    · have := h1 χ hχ
      rw [neg_zero, Real.rpow_zero, mul_one] at this
      have h2 : ‖d.constantTerm₂ j (d.R h χ) y‖ ≤ |B| := by
        by_cases e : j = d.p
        · have hH := hj e
          rw [e, hP, Data.flatSection_apply, norm_mul, Complex.norm_exp]
          refine (mul_le_mul_of_nonneg_left ((hB y).trans (mul_le_mul_of_nonneg_right (le_abs_self B)
            (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          nlinarith
        · rw [hQ j e]; simp
      rw [← hy _ mem]
      linarith [norm_sub_norm_le (d.R h χ y) (d.constantTerm₂ j (d.R h χ) y), le_abs_self (C * d.weightedL2Norm r χ)]
  have w0 : d.flatSection s w = 0 := by
    funext x
    set K := |C * d.weightedL2Norm r χ| + |B|
    have b2 : ∀ t : ℝ, Real.exp ((s.re + d.ρ) * t) * ‖d.flatSection s w x‖ ≤ K := fun t => by
      have := hf.basic.norm_constantTerm_le_of_ae_le d.p (d.z t x) (φ := d.R h χ) (ae_of_all _ fun u => bd _)
      rw [hP] at this
      refine le_trans (le_of_eq ?_) this
      simp only [Data.flatSection_apply, hf.sec.z w hw, hf.basic.H_z, norm_mul, Complex.norm_exp, Complex.norm_real,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.norm_eq_abs,
        Real.abs_exp, mul_add, add_mul, Real.exp_add]
      ring
    by_contra hne
    have hp : 0 < ‖d.flatSection s w x‖ := norm_pos_iff.2 hne
    have hneg : s.re + d.ρ ≠ 0 := by linarith
    have := b2 ((K / ‖d.flatSection s w x‖) / (s.re + d.ρ))
    rw [mul_div_cancel₀ _ hneg, ← le_div_iff₀ hp] at this
    linarith [Real.add_one_le_exp (K / ‖d.flatSection s w x‖)]
  rw [w0] at hP
  have rc : d.IsRapidlyDecreasingCusp (d.R h χ) := ⟨mem, fun j => by
    by_cases e : j = d.p
    · rw [e, hP]
    · exact hQ j e, fun r' => by
    obtain ⟨C', h'⟩ := rapid hf h r 0 |r'| (abs_nonneg _)
    exact ⟨_, (h' χ hχ hQ fun y _ => by rw [hP]; rfl).mono hf.basic (neg_abs_le r') le_rfl⟩⟩
  obtain ⟨B', h'⟩ := rc.2.2 0
  exact hf.basic.inj _ mem (Data.ae_eq_zero_of_integral_mul_conj_eq_zero (hf.basic.integrable_petersson_integrand mem h' rc).1 (hc _ rc))
end EisensteinContinuation
end
end
section
open MeasureTheory Filter Topology Metric
noncomputable section
namespace EisensteinContinuation
theorem coord_diff {X : Type} (𝒲 : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ 𝒲] (K : 𝒲 →ₗ[ℂ] ℂ)
    (w : ℂ → 𝒲) (S : Set ℂ) (hw : ∀ x, DifferentiableOn ℂ (fun s => (w s).1 x) S) :
    DifferentiableOn ℂ (fun s => K (w s)) S := by
  have hK : K ∈ Submodule.span ℂ (Set.range fun x : X => (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ) ∘ₗ 𝒲.subtype) := by
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker fun v hv => ?_
    have : v = 0 := Subtype.ext (funext fun x => (Submodule.mem_iInf _).1 hv x)
    simp [this]
  induction hK using Submodule.span_induction with
  | mem _ h => obtain ⟨x, rfl⟩ := h; exact hw x
  | zero => exact differentiableOn_const 0
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_mul c
variable {X : Type} {d : Data X}
theorem adm_summable (hf : d.Facts) {b} (hb : d.Adm b) {w} (hw : w ∈ d.𝒲) (x : X) :
    Summable fun γ => d.e γ * d.mulHeightFunction b w (d.act γ x) := by
  obtain ⟨B, hB⟩ := hf.sec.bd w hw
  obtain ⟨_, C, x₁, hx, hb⟩ := hb
  obtain ⟨_, _, h⟩ := godement_summable_and_tsum_le hf hx
  refine Summable.of_norm_bounded ((h x).1.mul_left (C * B)) fun γ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hf.basic.e_norm γ)).trans ?_
  rw [Data.mulHeightFunction, norm_mul]
  refine (mul_le_mul (hb _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hb _))).trans (le_of_eq ?_)
  simp only [add_mul, Real.exp_add]; ring
theorem Eis_smul (c : ℂ) (Φ : X → ℂ) : d.EisensteinSum (c • Φ) = c • d.EisensteinSum Φ := by
  funext x; simp only [Data.EisensteinSum, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]; congr 1; funext γ; ring
def EisensteinSeriesLinearMap (hf : d.Facts) {b} (hb : d.Adm b) : d.𝒲 →ₗ[ℂ] (X → ℂ) where
  toFun w := d.EisensteinSum (d.mulHeightFunction b w.1)
  map_add' v w := by
    funext x
    simp only [Data.EisensteinSum, Submodule.coe_add, Data.mulHeightFunction_add, Pi.add_apply, mul_add]
    exact (adm_summable hf hb v.2 x).tsum_add (adm_summable hf hb w.2 x)
  map_smul' c w := by simp only [Submodule.coe_smul, Data.mulHeightFunction_smul, Eis_smul, RingHom.id_apply]
theorem Mop_W (hf : d.Facts) {s : ℂ} (hs : d.ρ < s.re) {w} (hw : w ∈ d.𝒲) :
    ∃ w' ∈ d.𝒲, d.IntertwiningOperator (d.flatSection s w) = d.flatSection (-s) w' := by
  obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := Submodule.mem_sup.1 hw
  refine ⟨_, d.𝒲.add_mem (Submodule.mem_sup_right (hf.bruhat.M₁ s hs w₁ h₁))
    (Submodule.mem_sup_left (hf.bruhat.M₂ s hs w₂ h₂)), ?_⟩
  rw [Data.flatSection_add (-s), Data.flatSection_flatSection, Data.flatSection_flatSection, neg_add_cancel, Data.flatSection_zero, Data.flatSection_zero, Data.flatSection_add]
  funext x
  simp only [Data.IntertwiningOperator, Pi.add_apply, Data.flatSection]
  rw [integral_add (hf.bruhat.int _ (Data.adm_exp hs) w₁ (Submodule.mem_sup_left h₁) x)
    (hf.bruhat.int _ (Data.adm_exp hs) w₂ (Submodule.mem_sup_right h₂) x), mul_add]
theorem flatSection_hecke_iterate_mem_sectionSpace (hf : d.Facts) (h i s) {w} (hw : w ∈ d.𝒲) : d.flatSection (-s) ((d.R h)^[i] (d.flatSection s w)) ∈ d.𝒲 := by
  induction i with
  | zero => simpa [Data.flatSection_flatSection, Data.flatSection_zero] using hw
  | succ i ih =>
    have := hf.hecke.W h s _ ih
    rwa [Data.flatSection_flatSection, add_neg_cancel, Data.flatSection_zero, ← Function.iterate_succ_apply' (d.R h)] at this
theorem flatSection_finset_sum (s) {ι : Type} (t : Finset ι) (φ : ι → X → ℂ) : d.flatSection s (∑ i ∈ t, φ i) = ∑ i ∈ t, d.flatSection s (φ i) := by
  funext x; simp [Data.flatSection_apply, Finset.mul_sum]
theorem differentiable_hecke_iterate_flatSection (hf : d.Facts) (h i) {w} (hw : w ∈ d.𝒲) (x : X) :
    Differentiable ℂ fun s => (d.R h)^[i] (d.flatSection s w) x := by
  induction i generalizing x with
  | zero => simp only [Function.iterate_zero, id, Data.flatSection_apply]; fun_prop
  | succ i ih =>
    have := hf.sec.fd
    set b := Module.finBasis ℂ d.𝒲
    set v : ℂ → d.𝒲 := fun s => ⟨_, flatSection_hecke_iterate_mem_sectionSpace hf h i s hw⟩ with hv
    have e : ∀ s, (d.R h)^[i + 1] (d.flatSection s w) x = ∑ k, b.coord k (v s) * d.R h (d.flatSection s (b k).1) x := by
      intro s
      have h1 : (d.R h)^[i] (d.flatSection s w) = ∑ k, b.coord k (v s) • d.flatSection s (b k).1 := by
        have := congrArg (fun u : d.𝒲 => d.flatSection s u.1) (b.sum_repr (v s))
        simp only [hv, Data.flatSection_flatSection, add_neg_cancel, Data.flatSection_zero, Submodule.coe_sum, flatSection_finset_sum,
          Submodule.coe_smul, Data.flatSection_smul] at this
        exact this.symm
      rw [Function.iterate_succ_apply', h1, hf.hecke.sum h _ _ fun k _ =>
        d.𝒢.smul_mem _ (hf.basic.flatSection_mem_ambientSpace s (hf.basic.W_le (b k).2))]
      simp [hf.hecke.smul]
    simp only [e]
    refine Differentiable.fun_sum fun k _ => Differentiable.mul ?_ (hf.hecke.ent h _ (b k).2 x)
    refine differentiableOn_univ.1 (coord_diff d.𝒲 _ v _ fun y => Differentiable.differentiableOn ?_)
    simp only [hv, Data.flatSection_apply]
    exact Differentiable.mul (by fun_prop) (ih y)
theorem iterate_eis (hf : d.Facts) (h i) {s : ℂ} (hs : d.ρ < s.re) {w} (hw : w ∈ d.𝒲) :
    (d.R h)^[i] (d.EisensteinSum (d.flatSection s w)) = d.EisensteinSum ((d.R h)^[i] (d.flatSection s w)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := hf.hecke.eis h s hs _ (flatSection_hecke_iterate_mem_sectionSpace hf h i s hw)
    rw [Data.flatSection_flatSection, add_neg_cancel, Data.flatSection_zero] at this
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, this]
theorem exists_hecke_iterate_eq_zero_of_height_gt (hf : d.Facts) (h) : ∃ c : ℝ, ∀ (i : ℕ) T Φ, (∀ x, T < d.H x → Φ x = 0) →
    ∀ x, T + i * c < d.H x → (d.R h)^[i] Φ x = 0 := by
  obtain ⟨c, hc⟩ := hf.hecke.loc h
  refine ⟨c, fun i T Φ hΦ => ?_⟩
  induction i with
  | zero => simpa using hΦ
  | succ i ih =>
    intro x hx
    rw [Function.iterate_succ_apply', hc (T + i * c) _ 0 ih x (by push_cast at hx; linarith), hf.hecke.zero]
    rfl
structure Fn (d : Data X) (ℓ : (X → ℂ) → ℂ) : Prop where
  add : ∀ r B B', ∀ φ ∈ d.𝒞, ∀ φ' ∈ d.𝒞, d.Bd r B φ → d.Bd r B' φ' → ℓ (φ + φ') = ℓ φ + ℓ φ'
  smul : ∀ (c : ℂ) φ, ℓ (c • φ) = c * ℓ φ
  bd : ∀ r, ∃ C, ∀ φ ∈ d.𝒞, ∀ B, d.Bd r B φ → ‖ℓ φ‖ ≤ C * B
theorem boundedFunctional_constantTerm (hb : d.Basic) (j x) : Fn d fun φ => d.constantTerm₂ j φ x :=
  ⟨fun _ _ _ _ a _ b _ _ => by rw [hb.constantTerm_add₂ j a b]; rfl, fun c φ => by rw [Data.constantTerm_smul₂]; rfl,
    fun r => (hb.exists_norm_constantTerm_le_mul j x r).imp fun _ h φ _ => h φ⟩
theorem boundedFunctional_peterssonInner (hb : d.Basic) {c} (hc : d.IsRapidlyDecreasingCusp c) : Fn d fun φ => d.ip φ c :=
  ⟨fun _ _ _ _ a _ b h h' => hb.peterssonInner_add_left a h b h' hc, fun a φ => Data.peterssonInner_smul_left a φ c, fun r => hb.exists_norm_peterssonInner_le_mul r hc⟩
theorem integrable_and_norm_leviInner_le (hf : d.Facts) {c} (hc : c ∈ d.𝒵) (r : ℝ) : ∃ C, ∀ (g : d.A → ℂ) (B : ℝ),
    AEStronglyMeasurable g d.μL → (∀ a, ‖g a‖ ≤ B * d.nL a ^ r) →
    Integrable (fun a => g a * starRingEnd ℂ (c a)) d.μL ∧ ‖d.leviInner g c‖ ≤ C * B := by
  have := hf.levi.fin
  obtain ⟨B', h'⟩ := (hf.levi.Z c hc).2 (-r)
  refine ⟨B' * d.μL.real Set.univ, fun g B hg h => ?_⟩
  have key : ∀ a, ‖g a * starRingEnd ℂ (c a)‖ ≤ B' * B := fun a => by
    have n0 : 0 < d.nL a := one_pos.trans_le (hf.levi.one_le_leviNorm a)
    rw [norm_mul, Complex.norm_conj]
    refine (mul_le_mul (h _) (h' _) (norm_nonneg _) ((norm_nonneg _).trans (h _))).trans (le_of_eq ?_)
    rw [Real.rpow_neg n0.le]
    have := (Real.rpow_pos_of_pos n0 r).ne'
    field_simp
  exact ⟨Integrable.of_bound (hg.mul (Complex.continuous_conj.comp_aestronglyMeasurable (hf.levi.Z c hc).1))
    _ (ae_of_all _ key), (norm_integral_le_of_norm_le_const (ae_of_all _ key)).trans (le_of_eq (by ring))⟩
theorem res_add (Φ Φ' : X → ℂ) (x) : d.res (Φ + Φ') x = d.res Φ x + d.res Φ' x := by
  funext a; simp [Data.res, mul_add]
theorem res_smul (c : ℂ) (Φ : X → ℂ) (x) : d.res (c • Φ) x = c • d.res Φ x := by
  funext a; simp [Data.res]; ring
theorem leviRestriction_flatSection (hb : d.Basic) (s) (Φ : X → ℂ) (x) :
    d.res (d.flatSection s Φ) x = Complex.exp (s * d.H x) • d.res Φ x := by
  funext a; simp [Data.res, Data.flatSection_apply, hb.H_m]; ring
theorem leviInner_smul_left (a : ℂ) (g c : d.A → ℂ) : d.leviInner (a • g) c = a * d.leviInner g c := by
  simp only [Data.leviInner, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul _ _
theorem leviInner_add_left {g g' c : d.A → ℂ} (h : Integrable (fun a => g a * starRingEnd ℂ (c a)) d.μL)
    (h' : Integrable (fun a => g' a * starRingEnd ℂ (c a)) d.μL) :
    d.leviInner (g + g') c = d.leviInner g c + d.leviInner g' c := by
  simp only [Data.leviInner, Pi.add_apply, add_mul]; exact integral_add h h'
theorem fn_res (hf : d.Facts) (x) {c} (hc : c ∈ d.𝒵) : Fn d fun φ => d.leviInner (d.res (d.constantTerm₂ d.p φ) x) c := by
  refine ⟨fun r B B' φ a φ' b h h' => ?_, fun a φ => by rw [Data.constantTerm_smul₂, res_smul, leviInner_smul_left], fun r => ?_⟩
  · obtain ⟨C, r', hC⟩ := hf.levi.aux_boundedness r x
    obtain ⟨_, hi⟩ := integrable_and_norm_leviInner_le hf hc r'
    rw [hf.basic.constantTerm_add₂ _ a b, res_add, leviInner_add_left (hi _ _ (hf.levi.aestronglyMeasurable_constantTerm φ a x) (hC φ a B h)).1
      (hi _ _ (hf.levi.aestronglyMeasurable_constantTerm φ' b x) (hC φ' b B' h')).1]
  · obtain ⟨C, r', hC⟩ := hf.levi.aux_boundedness r x
    obtain ⟨C', hi⟩ := integrable_and_norm_leviInner_le hf hc r'
    exact ⟨C' * C, fun φ a B h => by
      rw [mul_assoc]; exact (hi _ _ (hf.levi.aestronglyMeasurable_constantTerm φ a x) (hC φ a B h)).2⟩
theorem res_W_int (hf : d.Facts) {w} (hw : w ∈ d.𝒲) (s x) {c} (hc : c ∈ d.𝒵) :
    Integrable (fun a => d.res (d.flatSection s w) x a * starRingEnd ℂ (c a)) d.μL ∧
      d.leviInner (d.res (d.flatSection s w) x) c = 0 := by
  refine ⟨?_, by rw [leviRestriction_flatSection hf.basic, leviInner_smul_left, hf.levi.orth w hw x c hc, mul_zero]⟩
  obtain ⟨B, hB⟩ := hf.sec.bd w hw
  obtain ⟨_, hi⟩ := integrable_and_norm_leviInner_le hf hc 0
  refine (hi _ (‖Complex.exp (s * d.H x)‖ * (B * Real.exp (d.ρ * d.H x)))
    (hf.levi.meas_D _ (hf.levi.flatSection_mem₂ s w (hf.levi.W_le hw)) x) fun a => ?_).1
  rw [leviRestriction_flatSection hf.basic, Real.rpow_zero, mul_one, Pi.smul_apply, norm_smul, Data.res, norm_mul]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hf.levi.γ_norm a)).trans ?_)
    (norm_nonneg _)
  simpa [hf.basic.H_m] using hB (d.mm a x)
theorem exists_constantTerm_eq_flatSection_add (hf : d.Facts) {s : ℂ} {f} (hw : f ∈ d.𝒲) {h r χ} (hχ : d.InWeightedL2 r χ)
    (e3 : ∀ j ≠ d.p, d.constantTerm₂ j (d.R h χ) = 0)
    (e4 : ∀ t x, d.constantTerm₂ d.p (d.R h χ) (d.z t x) - Complex.exp ((-s + d.ρ) * t) * d.constantTerm₂ d.p (d.R h χ) x =
      (Complex.exp ((s + d.ρ) * t) - Complex.exp ((-s + d.ρ) * t)) * d.flatSection s f x)
    (e5 : ∀ x, ∀ c ∈ d.𝒵, d.leviInner (d.res (d.constantTerm₂ d.p (d.R h χ)) x) c = 0) :
    ∃ w ∈ d.𝒲, d.constantTerm₂ d.p (d.R h χ) = d.flatSection s f + d.flatSection (-s) w := by
  set Ψ := d.constantTerm₂ d.p (d.R h χ)
  have mD : Ψ ∈ d.𝒟 := hf.levi.LeviCuspidalRapidDecay h r χ hχ e3
  have m2 : d.flatSection s (Ψ - d.flatSection s f) ∈ d.𝒟 :=
    hf.levi.flatSection_mem₂ s _ (d.𝒟.sub_mem mD (hf.levi.flatSection_mem₂ s f (hf.levi.W_le hw)))
  obtain ⟨w, hwW, hZ⟩ := hf.levi.proj _ m2 fun t x => by
    have := e4 t x
    simp only [Data.flatSection_apply, Pi.sub_apply, hf.basic.H_z, hf.sec.z f hw, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, neg_mul,
      Complex.exp_neg] at this ⊢
    have h0 := Complex.exp_ne_zero (s * t)
    rw [sub_eq_iff_eq_add.1 this]
    field_simp
    ring
  refine ⟨w, hwW, ?_⟩
  set g := d.flatSection s (Ψ - d.flatSection s f) - w with hg
  have e : Ψ = d.flatSection s f + d.flatSection (-s) w + d.flatSection (-s) g := by
    rw [add_assoc, ← Data.flatSection_add, hg, add_sub_cancel, Data.flatSection_flatSection, neg_add_cancel, Data.flatSection_zero, add_sub_cancel]
  have g0 : g = 0 := hf.levi.inj g (d.𝒟.sub_mem m2 (hf.levi.W_le hwW)) fun x => by
    have hc := hZ x
    obtain ⟨B, hB⟩ := (hf.levi.Z _ hc).2 0
    obtain ⟨_, hi⟩ := integrable_and_norm_leviInner_le hf hc 0
    have i3 := (hi _ B (hf.levi.Z _ hc).1 hB).1
    refine Data.ae_eq_zero_of_integral_mul_conj_eq_zero i3 ?_
    have := e5 x _ hc
    have i1 := res_W_int hf hw s x hc
    have i2 := res_W_int hf hwW (-s) x hc
    rw [e, res_add, res_add, leviInner_add_left (by simp only [Pi.add_apply, add_mul]; exact i1.1.add i2.1)
      (by rw [leviRestriction_flatSection hf.basic]; simpa [mul_assoc] using i3.const_mul _), leviInner_add_left i1.1 i2.1, i1.2, i2.2,
      leviRestriction_flatSection hf.basic, leviInner_smul_left] at this
    simpa [Data.leviInner] using this
  rw [e, g0]
  funext x; simp [Data.flatSection_apply]
end EisensteinContinuation
end
end
