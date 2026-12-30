import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.WideningPowers

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

def Pretheory.Primary (T : Pretheory I X) (L Λ ε τ : I.K) (θ : I.K := 1) : Prop := ∃ μ ≥ τ, ∀ᶠ w in atTop, ∃ ξ, ∃ Y ≤ T.gen.β w,
  T.rk.gap (T.gen.β w) Y ≤ μ ∧ T.Ht ξ Y (ε * μ) ∧ (1 - ε) * μ ≤ T.reward (.window L) θ w (ξ - w.log - Λ) Y

variable {L Λ Λ' ε ε' τ τ' θ : I.K}

theorem Pretheory.Primary.mono {T : Theory I X} (h : T.Primary L Λ ε τ θ) (hΛ : Λ ≤ Λ') (hε : ε ≤ ε') (hτ : τ' ≤ τ) :
    T.Primary L Λ' ε' τ' θ := by
  obtain ⟨μ, le, h⟩ := h
  refine ⟨μ, hτ.trans le, h.mono fun w ⟨ξ, Y, hY, a, b, c⟩ => ?_⟩
  have := (T.rk.gap_nonneg ..).trans a
  exact ⟨ξ, Y, hY, a, b.mono (by gcongr), le_trans (by gcongr) (c.trans (T.reward_anti_depth _ _ hY (by linarith)))⟩

theorem Pretheory.Ht.window {T : Theory I X} {A} {Y : T.gen.Noise A} {ξ δ H} (h : T.Ht ξ Y H) (hL : I.logU ≤ L)
    (deep : ξ - δ ≤ L / 4) : T.Ht (δ + (PrimeSet.window L).logCard) Y 0 := h.vanish' fun c _ => by
  have := c.mul_log_le_logU 4
  push_cast at this
  linarith [PrimeSet.half_le_logCard (I.large_logU.mono hL), le_abs_self c.log]

theorem Theory.primary_of_fan (T : Theory I X) (hL : I.logU ^ (T.const + 2) ≤ L) (hΛ : I.logU ^ (T.const + 2) ≤ Λ)
    (hε : I.logU⁻¹ ≤ ε) : T.Primary L Λ ε 1 := by
  have f := I.large_logU
  have pos := f.pos
  have pC := pow_pos pos T.const
  have l₀ := f.pow (n := T.const + 2) (by simp)
  refine ⟨I.logU ^ (T.const + 2) + I.logU ^ T.const, by linarith [l₀.one_le], (eventually_ge_atTop (2 * L)).mono fun w hw => ?_⟩
  obtain ⟨F, hF, ht, rk, h⟩ := T.fans 1 (I.logU ^ (T.const + 2)) w 0 one_pos (pow_le_pow_right₀ f.one_le (by simp)) (by linarith)
  have h := h L hL (by linarith)
  have small : 3 * I.logU ^ T.const ≤ ε * (I.logU ^ (T.const + 2) + I.logU ^ T.const) := calc
    _ ≤ I.logU * I.logU ^ T.const := by gcongr; exact f.ofNat_le 3
    _ = I.logU⁻¹ * I.logU ^ (T.const + 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul hε (by linarith) l₀.pos.le ((inv_pos.2 pos).le.trans hε)
  have w₁ : 1 ≤ w := by linarith [l₀.one_le]
  have e : T.rk.gap (T.gen.β w) F = w - T.rk.dim F := by rw [T.rk.gap_of_ge hF, T.rk.dim_β (by linarith)]
  rw [abs_le] at rk
  refine ⟨_, F, hF, by linarith, ht.mono (by linarith),
    le_trans ?_ (T.reward_anti_depth (δ' := 0) _ _ hF (by linarith [K.log_nonneg w₁]))⟩
  rw [Pretheory.reward, Family.mean_congr _ (g := fun p => T.rk.gap (T.gen.β w) F -
    (T.marking₂ p none 0).gap (p.pow 1 • T.loc.β (w - 1 * p.log)) (T.hat F)) fun p _ => ?_, Family.mean_sub _, Family.mean_const]
  · linarith
  · rw [← T.gap_β_hat p none 0 hF, ← Rank.coker_add_gap _ _ (p.pow 1), p.size_pow zero_le_one, add_sub_cancel_right]

theorem Theory.primary_of_leg (T : Theory I X) {D : Div I X} {Q w w' u u' ξ δ μ : I.K} (h : D.Within Q) (hw : Q ^ 10 ≤ w) (hu : Q⁻¹ ≤ u)
    (hL : I.logU ≤ L) (hθ : 0 < θ) (wide : θ * (L + 1) ≤ w) (hw' : w + θ * (L + 1) ≤ w') (lt : u < u')
    (hμ : T.corank D.B w ξ u ≤ μ) (pos : 0 < ε) (le : (1 - ε) * μ ≤ T.reward (.window L) θ w' δ (T.piece D.B w' ξ u'))
    (deep : ξ - δ ≤ L / 4) : T.Primary L (ξ - δ - w.log + (4 / ε).log) ε μ θ := by
  have l := I.large_logU.mono hL
  have q : Q.Large := let ⟨p, k⟩ := D.s.exists_mem; (h.large p k).mono (h.below p k)
  have w₀ := (pow_pos q.pos _).trans_le hw
  have μ₀ := (T.corank_nonneg ..).trans hμ
  refine ⟨μ, le_rfl, (eventually_gt_atTop w).mono fun W hW => ?_⟩
  have W₀ := w₀.trans hW
  have r : 0 < (W - w) / (w / 2) := div_pos (sub_pos.2 hW) (half_pos w₀)
  obtain ⟨n, n₁, n₂⟩ : ∃ n : I.N, (W - w) / (w / 2) ≤ n.val ∧ n.val < (W - w) / (w / 2) + 1 :=
    ⟨_, K.le_ceil ((W - w) / (w / 2)), K.ceil_lt_add_one r.le⟩
  have n₀ := r.trans_le n₁
  have ht : (W - w) / n.val ∈ Set.Icc 0 (w - Q ^ 8) := ⟨(div_pos (sub_pos.2 hW) n₀).le, by
    have := q.mul_pow_le 2 (show 8 < 10 by simp)
    push_cast at this
    linarith [(div_le_comm₀ (half_pos w₀) n₀).1 n₁]⟩
  obtain ⟨Y, hY, rk, -, Z, span, coker⟩ := T.exists_wide h hw hu ht n ξ
  rw [mul_div_cancel₀ _ n₀.ne', add_sub_cancel] at hY rk coker
  refine ⟨ξ + W.log - w.log + (4 / ε).log, Y, hY, rk.trans hμ, (span.ht.scale (c := w / W / (4 / ε)) (by positivity) ?_).mono ?_, ?_⟩
  · rw [K.log_div (div_pos w₀ W₀) (by positivity), K.log_div w₀ W₀]
    linarith
  · have a : n.val + 1 ≤ 4 * W / w := by
      have : (W - w) / (w / 2) + 2 + 2 * (W / w) = 4 * W / w := by field_simp; ring
      linarith [div_pos W₀ w₀]
    have b := (T.height_le _ _ _ _ (T.ht_corank D w ξ ((inv_pos.2 q.pos).le.trans hu))).trans hμ
    calc _ ≤ w / W / (4 / ε) * (4 * W / w * μ) := by gcongr; exact T.height_nonneg ..
      _ = _ := by field_simp
  · have typ : T.Typical (.window L) δ Y Z := let ⟨A, f, V, a, b⟩ := span; Pretheory.Spans.typical ⟨A, f, V, a.window hL deep, b⟩
    rw [show ξ + W.log - w.log + (4 / ε).log - W.log - (ξ - δ - w.log + (4 / ε).log) = δ by ring]
    refine le.trans (Family.mean_mono_ae _ (((Family.ae_mem _).and typ.same).mono fun p ⟨hp, same⟩ => ?_))
    have s : (p.pow θ).size ≤ θ * (L + 1) := by
      rw [p.size_pow hθ.le]
      gcongr
      linarith [PrimeSet.log_le l ((PrimeSet.mem_family _).1 hp)]
    refine (coker p δ w' u' _ (p.pow_ne_zero θ) (by linarith) (by linarith) lt).trans ((Rank.coker_le_add _ _ _ (T.hat Y) _).trans ?_)
    rw [(same none δ le_rfl).le, add_zero]

end FiniteCoverTheory.DivisibilityMarkings
