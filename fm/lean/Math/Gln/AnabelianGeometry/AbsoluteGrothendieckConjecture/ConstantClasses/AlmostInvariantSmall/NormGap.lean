import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem β_up : ∃ C : ℝ, 0 < C ∧ ∀ b, ‖D.β b‖ ≤ C * ‖b‖ := by
  have h0 : 0 ≤ ∑ i, ‖D.β (Pi.single i 1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ i, ‖D.β (Pi.single i 1)‖, by linarith, fun b => ?_⟩
  rw [D.β_lin b]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul, D.norm_embedding_padicInt, mul_comm]
  have h1 : ‖D.β (Pi.single i 1)‖ ≤ ∑ i, ‖D.β (Pi.single i 1)‖ :=
    Finset.single_le_sum (f := fun i => ‖D.β (Pi.single i 1)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact mul_le_mul (by linarith) (norm_le_pi_norm b i) (norm_nonneg _) (by linarith)

theorem exists_norm_beta_act_sub_le : ∃ Q : ℝ, 0 < Q ∧ ∀ (σ : D.Γ) (e : ℝ), 0 ≤ e → (∀ b j, ‖(D.act σ b - b) j‖ ≤ e) →
    ∀ a, ‖D.β (D.act σ a - a)‖ ≤ Q * e * ‖D.β a‖ := by
  obtain ⟨C, hC, hup⟩ := β_up D
  obtain ⟨c, hc, hlow⟩ := D.β_low
  refine ⟨C / c, div_pos hC hc, fun σ e he hσ a => ?_⟩
  have h1 : ‖D.act σ a - a‖ ≤ e * ‖a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have ea : a = ∑ i, a i • (Pi.single i 1 : Fin h → ℤ_[p]) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have e1 : D.act σ a - a = ∑ i, a i • (D.act σ (Pi.single i 1) - Pi.single i 1) := by
      conv_lhs => rw [ea]
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_sub]
    rw [e1, Finset.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_comm]
    exact mul_le_mul (hσ _ j) (norm_le_pi_norm a i) (norm_nonneg _) he
  have h2 : ‖a‖ ≤ ‖D.β a‖ / c := by rw [le_div_iff₀ hc, mul_comm]; exact hlow a
  calc ‖D.β (D.act σ a - a)‖ ≤ C * (e * ‖a‖) := (hup _).trans (mul_le_mul_of_nonneg_left h1 hC.le)
    _ ≤ C * (e * (‖D.β a‖ / c)) := by gcongr
    _ = C / c * e * ‖D.β a‖ := by ring

theorem exists_eq_pow_smul_primitive {a : Fin h → ℤ_[p]} (ha : a ≠ 0) :
    ∃ (k : ℕ) (b : Fin h → ℤ_[p]), 1 ≤ ‖b‖ ∧ a = (p : ℤ_[p]) ^ k • b := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ha
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖a i‖) ⟨i0, Finset.mem_univ _⟩
  have hai : a i ≠ 0 := by
    intro h0
    have := hi i0 (Finset.mem_univ _)
    rw [h0, norm_zero] at this
    exact hi0 (norm_le_zero_iff.1 this)
  have hn := PadicInt.norm_eq_zpow_neg_valuation hai
  have hd : ∀ j, ∃ b, a j = (p : ℤ_[p]) ^ (a i).valuation * b := fun j =>
    Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1
      ((hi j (Finset.mem_univ _)).trans hn.le))
  choose b hb using hd
  refine ⟨(a i).valuation, b, le_trans ?_ (norm_le_pi_norm b i), funext fun j => hb j⟩
  have h1 := congrArg norm (hb i)
  rw [norm_mul, PadicInt.norm_p_pow, ← hn] at h1
  have h2 : 0 < ‖a i‖ := norm_pos_iff.2 hai
  nlinarith

theorem exists_finite_norm_beta_values : ∃ V : Set (Fin h → ℤ_[p]), V.Finite ∧ (∀ x ∈ V, 0 < ‖D.β x‖) ∧
    ∀ b, 1 ≤ ‖b‖ → ∃ x ∈ V, ‖D.β b‖ = ‖D.β x‖ := by
  obtain ⟨C, hC, hup⟩ := β_up D
  obtain ⟨c, hc, hlow⟩ := D.β_low
  have hS : IsCompact {b : Fin h → ℤ_[p] | 1 ≤ ‖b‖} :=
    (isClosed_le continuous_const continuous_norm).isCompact
  obtain ⟨V, hVS, hV, hcov⟩ := finite_cover_balls_of_compact hS (div_pos hc hC)
  have hx : ∀ x ∈ V, c ≤ ‖D.β x‖ := fun x hx =>
    le_trans (le_mul_of_one_le_right hc.le (hVS hx)) (hlow x)
  refine ⟨V, hV, fun x h => hc.trans_le (hx x h), fun b hb => ?_⟩
  obtain ⟨x, hxV, hbx⟩ := Set.mem_iUnion₂.1 (hcov hb)
  refine ⟨x, hxV, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hC] at hbx
  have h1 : ‖D.β (b - x)‖ < ‖D.β x‖ := by
    have := hup (b - x); have := hx x hxV; linarith
  have e := (D.β_add (b - x) x).1
  rw [sub_add_cancel] at e
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le]

theorem exists_norm_gap_above_expConvergenceRadius : ∃ X0 : ℝ, expConvergenceRadius p < X0 ∧ ∀ n a, ¬ D.InLevelSublattice n a → X0 ≤ D.r n * ‖D.β a‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom := expConvergenceRadius_pos₂ p
  have hcr : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  obtain ⟨V, hV, hpos, hval⟩ := exists_finite_norm_beta_values D
  have hw : ∀ w : ℝ, ∃ X : ℝ, expConvergenceRadius p < X ∧ (0 < w → ∀ m : ℤ, expConvergenceRadius p < (p : ℝ) ^ m * w → X ≤ (p : ℝ) ^ m * w) := by
    intro w
    by_cases hw : 0 < w
    · obtain ⟨m0, h1, h2⟩ := exists_mem_Ico_zpow (div_pos hom hw) hp1
      refine ⟨(p : ℝ) ^ (m0 + 1) * w, (div_lt_iff₀ hw).1 h2, fun _ m hm => ?_⟩
      have h3 : (p : ℝ) ^ m0 < (p : ℝ) ^ m := h1.trans_lt ((div_lt_iff₀ hw).2 hm)
      rw [zpow_lt_zpow_iff_right₀ hp1] at h3
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp1.le (by omega)) hw.le
    · exact ⟨expConvergenceRadius p + 1, by linarith, fun h => absurd h hw⟩
  choose X hX1 hX2 using hw
  have hex : ∃ X0 : ℝ, expConvergenceRadius p < X0 ∧ ∀ x ∈ V, X0 ≤ X (‖D.cr‖ * ‖D.β x‖) := by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact ⟨expConvergenceRadius p + 1, by linarith, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x0, -, h0⟩ := Set.exists_min_image V (fun x => X (‖D.cr‖ * ‖D.β x‖)) hV hne
      exact ⟨_, hX1 _, h0⟩
  obtain ⟨X0, h1, h2⟩ := hex
  refine ⟨X0, h1, fun n a ha => ?_⟩
  have hlt : expConvergenceRadius p < D.r n * ‖D.β a‖ := lt_of_le_of_ne (not_lt.1 ha) (D.ne_expConvergenceRadius n a).symm
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ (D.Tn_zero_add_neg_act n).1)
  obtain ⟨k, b, hb, rfl⟩ := exists_eq_pow_smul_primitive ha0
  obtain ⟨x, hx, hbx⟩ := hval b hb
  have e : D.r n * ‖D.β ((p : ℤ_[p]) ^ k • b)‖ = (p : ℝ) ^ ((n : ℤ) - k) * (‖D.cr‖ * ‖D.β x‖) := by
    rw [(D.β_smul _ _).1, norm_mul, D.norm_embedding_padicInt, PadicInt.norm_p_pow, hbx, PB.r, sub_eq_add_neg,
      zpow_add₀ (by positivity), zpow_natCast]
    ring
  rw [e] at hlt ⊢
  exact (h2 x hx).trans (hX2 _ (mul_pos hcr (hpos x hx)) _ hlt)

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
