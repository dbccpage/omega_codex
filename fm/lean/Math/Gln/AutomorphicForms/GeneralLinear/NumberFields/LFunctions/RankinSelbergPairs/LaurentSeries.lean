import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.WhittakerSupport
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TemperedFunctions

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Series

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {W : GLv v n → ℂ} {t : kv v}

variable (le : m ≤ n) {d : Datum v n m}
theorem smN_left (h : IsWhittaker L.ψ d.W) (h' : IsWhittaker L.ψ⁻¹ d.W') (k : IsLocallyConstant d.Φ) (k' : HasCompactSupport d.Φ) : SmN v (d.left le) := by
  obtain ⟨h1, t, ht, h2⟩ := h
  obtain ⟨h3, t', ht', h4⟩ := h'
  obtain ⟨r, hr, h5⟩ := levelInvariant_row k k'
  obtain ⟨s, s0, -, s1, s2⟩ := exists_small ht ht'
  obtain ⟨s', s0', -, s3, s4⟩ := exists_small s0 hr
  refine ⟨fun u g hu => ?_, s', s0', smoothOfLevel_iff.2 fun κ hκ g => ?_⟩
  · rw [Datum.left, Datum.left, map_mul, h1 _ _ (uni_up le hu).1, h3 _ _ hu, (uni_up le hu).2, lastRow_unipotent_mul₄ hu, mul_mul_mul_comm, AddChar.inv_apply, ← AddChar.map_add_eq_mul]
    simp
  · rw [Datum.left, Datum.left, map_mul, smoothOfLevel_iff.1 h2 _ (Kl_up le (Kl_mono (s3.trans s1) hκ)), smoothOfLevel_iff.1 h4 _ (Kl_mono (s3.trans s2) hκ), lastRow_mul₂, h5 _ (Kl_mono s4 hκ)]

theorem converges {A : GLv v m → ℂ} {D : ℕ} (hD : ∀ l : Fin m → ℤ, ∀ o ∈ KO v m, A (dg (fun i => L.ϖ ^ l i) * o) ≠ 0 → ∀ i, -D ≤ l i)
    (h : ∀ σ > (0 : ℝ), ∃ C, ∀ l : Fin m → ℤ, ∀ o ∈ KO v m, ‖A (dg (fun i => L.ϖ ^ l i) * o)‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l - (n - m) / 2 * ∑ i, (l i : ℝ))) :
    Converges L.μ L.ϖ n A := by
  intro s hs
  have q1 := one_lt_q (v := v)
  have q0 : 0 < q v := by linarith
  obtain ⟨C, H⟩ := h (s.re / 2) (by linarith)
  have S := ((Equiv.addRight fun _ => (D : ℤ)).summable_iff.2 (Proofs₂.HolomorphicSeriesIntegral.summable_zpow_sum_nonneg_int_tuple m (q v ^ (-(s.re / 2))) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg q1 (by linarith)))).mul_left (|C| * q v ^ (3 * (s.re / 2) * (m * D)))
  refine S.of_norm_bounded fun l => ?_
  show _ ≤ _ * if 0 ≤ l + fun _ => (D : ℤ) then (_ : ℝ) ^ ∑ i, (l i + D) else 0
  split_ifs with hl
  · refine (norm_cell_le' L (C := |C| * q v ^ (s.re / 2 * ∑ i, |(l i : ℝ)| - twoRhoPairing l - s.re * ∑ i, (l i : ℝ))) fun o ho => ?_).trans ?_
    · rw [norm_real, norm_norm, power, norm_mul, norm_det_cell L ho, norm_exp, Real.log_zpow]
      refine (mul_le_mul_of_nonneg_right ((H l o ho).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, Real.rpow_def_of_pos q0, Real.rpow_def_of_pos q0, ← Real.exp_add, re_mul_ofReal]
      congr 2
      simp; ring
    · rw [mul_left_comm, mul_assoc, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0, ← Real.rpow_add q0]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1.le ?_) (abs_nonneg C)
      have : ∑ i, |(l i : ℝ)| ≤ ∑ i, ((l i : ℝ) + 2 * D) := Finset.sum_le_sum fun i _ => by
        have h1 : (0 : ℝ) ≤ l i + D := by exact_mod_cast hl i
        have h2 : (0 : ℝ) ≤ D := D.cast_nonneg
        exact abs_le.2 ⟨by linarith, by linarith⟩
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this ⊢
      push_cast
      nlinarith
  · rw [cell_const L (a := 0) fun o ho => ?_]
    · simp
    · have : A (dg (fun i => L.ϖ ^ l i) * o) = 0 := by
        by_contra h0
        exact hl fun i => by have := hD l o ho h0 i; simp; omega
      simp [power, this]

theorem expansion {A : GLv v m → ℂ} {D : ℕ} (hD : ∀ l : Fin m → ℤ, ∀ o ∈ KO v m, A (dg (fun i => L.ϖ ^ l i) * o) ≠ 0 → ∀ i, -D ≤ l i) (h : Converges L.μ L.ϖ n A) :
    ∃ a : ℤ → ℂ, (∀ᶠ k in atBot, a k = 0) ∧ ∀ s : ℂ, 0 < s.re → HasSum (fun k => a k * qs v s ^ k) (zeta L.μ L.ϖ n A s) := by
  refine ⟨fun k => ∑' l : (fun l : Fin m → ℤ => ∑ i, l i) ⁻¹' {k}, cell L.μ L.ϖ (power n A 0) l, (eventually_lt_atBot (∑ _ : Fin m, -(D : ℤ))).mono fun k hk => ?_, fun s hs => ?_⟩
  · refine (tsum_congr fun l => ?_).trans tsum_zero
    rw [cell_const L (a := 0) fun o ho => ?_, mul_zero]
    by_contra h0
    exact hk.not_ge ((Finset.sum_le_sum fun i _ => hD l o ho (left_ne_zero_of_mul h0) i).trans_eq l.2)
  · unfold zeta
    convert ((h s hs).norm.of_norm_bounded (norm_cell_le L _)).hasSum.tsum_fiberwise fun l => ∑ i, l i using 2 with k
    rw [← tsum_mul_right]
    exact tsum_congr fun l => by rw [cell_power L n A s, show ∑ i, l.1 i = k from l.2]

theorem left (hm : 0 < m) (hd : d ∈ rankinSelbergData {W | IsWhittaker L.ψ W ∧ L.Tempered W} {W | IsWhittaker L.ψ⁻¹ W ∧ L.Tempered W}) : SmN v (d.left le) ∧ Converges L.μ L.ϖ n (d.left le) ∧
    ∃ a : ℤ → ℂ, (∀ᶠ k in atBot, a k = 0) ∧ ∀ s : ℂ, 0 < s.re → HasSum (fun k => a k * qs v s ^ k) (zeta L.μ L.ϖ n (d.left le) s) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hd
  obtain ⟨D, hD⟩ := lower L le hm d h1 h6
  have q0 : 0 < q v := one_pos.trans one_lt_q
  have c : Converges L.μ L.ϖ n (d.left le) := converges L hD fun σ hσ => by
    obtain ⟨C, H⟩ := tempered_up le h2 (half_pos hσ)
    obtain ⟨C', H'⟩ := h4 _ (half_pos hσ) _ isCompact_integralGL₇
    obtain ⟨R, hR⟩ := h5.continuous.bounded_above_of_compact_support h6
    refine ⟨C * C' * max R 1, fun l o ho => ?_⟩
    rw [Datum.left, norm_mul, norm_mul]
    have a := mul_le_mul (H l o ho) (H' l o ho) (norm_nonneg _) ((norm_nonneg _).trans (H l o ho))
    refine (mul_le_mul a (d := max R 1) (by split_ifs; exacts [(hR _).trans (le_max_left _ _), by simp]) (norm_nonneg _) (le_trans (by positivity) a)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add q0, mul_right_comm]
    congr 2; ring
  exact ⟨smN_left L le h1 h3 h5 h6, c, expansion L hD c⟩

end Series
open Series in
theorem s_series (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_series K := by
  intro v L n m le hm
  refine ⟨fun t ht => by simpa only [extendByZero_block le] using support L le ht, fun d hd A hA => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl
  · exact left L le hm hd
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hd
  obtain ⟨k1, t, ht, k2⟩ := h1.sharp le
  obtain ⟨ν, hν⟩ := rowIntegral_act L.inv le ht
  have e : d.right L.μ L.ψ = Datum.left ⟨act ν (sharp m d.W), sharp m d.W', hat L.μ L.ψ d.Φ⟩ le := funext fun h => by
    rw [Datum.right, show rowIntegral L.μ _ h = _ from hν _ k1 k2 h]; rfl
  rw [e]
  exact left L.inv le hm ⟨⟨(h1.sharp le).act ν, tempered_act (tempered_sharp le h2) ν⟩, ⟨h3.sharp le_rfl, tempered_sharp le_rfl h4⟩, (test_hat L h5 h6).1, (test_hat L h5 h6).2.1⟩

end GeneralLinearForms.Pairs
