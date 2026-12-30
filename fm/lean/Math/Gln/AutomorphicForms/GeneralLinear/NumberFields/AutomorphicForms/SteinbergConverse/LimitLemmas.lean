import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CuspHeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg.Limit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)
open GeneralLinearForms.Steinberg.Cusp

theorem geo (u : ℕ → ℂ) (b : ℝ) (N : ℕ) (h : ∀ i ≥ N, ‖u (i + 1) - u i‖ ≤ b * (1 / 2) ^ i) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧ ‖limUnder atTop u - u N‖ ≤ 2 * b * (1 / 2) ^ N := by
  have hu (j : ℕ) : dist (u (j + N)) (u (j + 1 + N)) ≤ b * (1 / 2) ^ N * (1 / 2) ^ j := by
    rw [dist_comm, dist_eq_norm, add_right_comm, mul_assoc, ← pow_add, add_comm N]
    exact h _ (Nat.le_add_left _ _)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun j => u (j + N)) _ _ (by norm_num) hu)
  have := dist_le_of_le_geometric_of_tendsto₀ (f := fun j => u (j + N)) _ _ (by norm_num) hu hl
  have hl' := (tendsto_add_atTop_iff_nat N).1 hl
  rw [hl'.limUnder_eq]
  refine ⟨hl', ?_⟩
  rw [zero_add, dist_comm, dist_eq_norm] at this
  exact this.trans_eq (by ring)
theorem half (b : ℝ) : Tendsto (fun i : ℕ => b * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul b
theorem cont_lim {X : Type} [TopologicalSpace X] (F : ℕ → X → ℂ) (l b : X → ℝ) (hF : ∀ i, Continuous (F i)) (hl : Continuous l) (hb : Continuous b)
    (h : ∀ p (i : ℕ), l p ≤ i → ‖F (i + 1) p - F i p‖ ≤ b p * (1 / 2) ^ i) : Continuous fun p => limUnder atTop (F · p) := by
  refine TendstoLocallyUniformly.continuous (F := F) (p := atTop) (Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_)
    (.of_forall hF)
  refine ⟨_, (hl.continuousAt.eventually_lt_const (lt_add_one (l x))).and (hb.continuousAt.eventually_lt_const (lt_add_one (b x))), ?_⟩
  filter_upwards [(half (2 * (b x + 1))).eventually_lt_const hε, tendsto_natCast_atTop_atTop.eventually_ge_atTop (l x + 1)] with i h1 h2 y hy
  rw [dist_eq_norm]
  refine ((geo (F · y) (b y) i fun j hj => h y j (hy.1.le.trans (h2.trans (Nat.cast_le.2 hj)))).2.trans ?_).trans_lt h1
  have := hy.2.le
  gcongr

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {v w : Pl k}
def Good (C x : ℝ) (g : G k (n + 1)) : Prop := Thick g (Real.exp ((1 + dl n / 4) * lnd g / n)) ∧ lnd g ≤ x ∧
  C * Real.exp ((1 / n - dl n) * lnd g) * ht (lastColumn g) < 1
theorem rdy (H : St_ht k) (hn : 1 ≤ n) : ∃ C > (0 : ℝ), ∀ (w : Pl k) x (g : G k (n + 1)), Good C x g → ‖lastRow₄ (gv w g)‖ ≤ 1 → FirstColumnOnLastAxis (gv w g) → Ready w g := by
  obtain ⟨C, Cp, h⟩ := H.main n hn
  refine ⟨C, Cp, fun w x g hg hr ha => ⟨hr, hg.1, fun ξ hξ => ?_⟩⟩
  by_cases e : ξ.1 (Fin.last n) = 0
  · rw [pv_vecMul₂]; exact ha.vec (by simp [ra, e])
  · have p : 0 < ht (lastColumn g) := by
      have := ((H.prim _ g⁻¹).1 _ (col_ne 1)).2.2.2
      have e := lastColumn_rat 1 g
      rw [inv_one, map_one, one_mul] at e
      rwa [e]
    refine absurd (((h g ξ.1 ξ.2).2.2.2.2.1 e).trans ?_) hg.2.2.not_ge
    gcongr
theorem Good.good_mul_integral (H : St_ht k) (hn : 1 ≤ n) {C x : ℝ} (Cp : 0 < C) {g : G k (n + 1)} (h : Good C x g) {κ : AdicGeneralLinear w (n + 1)} (hκ : κ ∈ KO w (n + 1)) :
    Good C x (g * finitePlaceEmbedding w κ) := by
  rw [Good, logNormDet_mul_maximalCompact _ hκ]
  refine ⟨thick_j (c := 0) H hn (Real.exp_zero ▸ Bd.bounded_entries_of_mem_integral (inv_mem hκ)) h.1 (by simp), h.2.1, lt_of_le_of_lt ?_ h.2.2⟩
  have := ht_lastColumn_mul_jFin_le H hn g hκ
  gcongr
theorem lg (p : G k n) : 1 ≤ hh p ∧ 0 ≤ Real.log (hh p) :=
  ⟨((s_GodementJacquet_St_ht k n).one p).1, Real.log_nonneg ((s_GodementJacquet_St_ht k n).one p).1⟩
theorem far (H : St_ht k) (hn : 1 ≤ n) {ϖ} (hϖ : Unif v ϖ) (C x Z : ℝ) : ∃ N ≥ (0 : ℝ), ∀ (p : G k (n + 1)) (i : ℕ),
    FirstColumnOnLastAxis (gv v p) → ht (lastColumn p) = Z → N * (1 + Real.log (hh p)) ≤ i → Good C x (p * finitePlaceEmbedding v (D n (ϖ ^ i))) := by
  obtain ⟨C', Cp', h⟩ := H.main n hn
  obtain ⟨c, hc, -⟩ := s_GodementJacquet_St_ht2 k (n + 1)
  obtain ⟨d0, -, d1, d2⟩ := delta_pos_and_le_one_div_eight hn
  have N1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have β : 0 < 1 / n - dl n := by rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have L := lq0 v
  obtain ⟨x', x1, x2⟩ : ∃ x', x' ≤ x ∧ (1 / n - dl n) * x' ≤ -(C * Z) :=
    ⟨min x (-(C * Z) / (1 / n - dl n)), min_le_left _ _, (le_div_iff₀' β).1 (min_le_right _ _)⟩
  refine ⟨(4 * (|Real.log C'| + Module.finrank ℚ k + 2 * c) / dl n + (c + |x'|)) / Real.log (q v), by positivity, fun p i ha hZ hi => ?_⟩
  obtain ⟨h1, h2⟩ := lg p
  have hp := abs_le.1 (hc p)
  rw [div_mul_eq_mul_div, div_le_iff₀ L, add_mul] at hi
  have i1 : 4 * (|Real.log C'| + Module.finrank ℚ k + 2 * c) / dl n * (1 + Real.log (hh p)) ≤ i * Real.log (q v) :=
    le_trans (le_add_of_nonneg_right (by positivity)) hi
  have i2 : (c + |x'|) * (1 + Real.log (hh p)) ≤ i * Real.log (q v) := le_trans (le_add_of_nonneg_left (by positivity)) hi
  rw [div_mul_eq_mul_div, div_le_iff₀ d0] at i1
  have T : Thick p (Real.exp (-(Real.log C' + Module.finrank ℚ k * Real.log (hh p)))) := fun ξ => by
    rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log Cp', Real.exp_log (one_pos.trans_le h1), inv_le_iff_one_le_mul₀' (by positivity)]
    exact (h p ξ.1 ξ.2).2.2.1
  have t0 : 0 ≤ i * Real.log (q v) := by positivity
  have b := (bd_D (n := n) hϖ i).2
  rw [Good, logNormDet_mul_diagonal hϖ, lastColumn_D ha, hZ]
  generalize i * Real.log (q v) = t at *
  generalize Real.log (hh p) = l at *
  have le : lnd p - n * t ≤ x' := by nlinarith [neg_abs_le x', abs_nonneg x']
  refine ⟨thick_j H hn b T ?_, le.trans x1, ?_⟩
  · have c0 : 0 ≤ (c : ℝ) * (1 + l) := by positivity
    have e : (1 + dl n / 4) * (lnd p - n * t) / n = (1 + dl n / 4) * (lnd p / n) - t - t * dl n / 4 := by field_simp; ring
    have e1 : lnd p / n ≤ c * (1 + l) := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have e2 : (1 + dl n / 4) * (lnd p / n) ≤ 2 * (c * (1 + l)) := by nlinarith
    have e3 : (0 : ℝ) ≤ Module.finrank ℚ k := by positivity
    rw [e]
    nlinarith [le_abs_self (Real.log C'), mul_nonneg (abs_nonneg (Real.log C')) h2]
  · have e : (1 / n - dl n) * (lnd p - n * t) ≤ -(C * Z) := (mul_le_mul_of_nonneg_left le β.le).trans x2
    rw [mul_right_comm, ← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-((1 / n - dl n) * (lnd p - n * t)))]
theorem shift {P : G k (n + 1)} (hP : gv w P ∈ KO w (n + 1)) : ∃ κ ∈ KO w (n + 1), ∀ a : G k n,
    ‖lastRow₄ (gv w (up n.le_succ a * P * finitePlaceEmbedding w κ))‖ ≤ 1 ∧ FirstColumnOnLastAxis (gv w (up n.le_succ a * P * finitePlaceEmbedding w κ)) ∧
    ∀ t, up n.le_succ (a * finitePlaceEmbedding w t) * P * finitePlaceEmbedding w κ = up n.le_succ a * P * finitePlaceEmbedding w κ * finitePlaceEmbedding w (low w t) := by
  have hπ : up n.le_succ (wl n)⁻¹ * (wl (n + 1))⁻¹ ∈ KO w (n + 1) := mul_mem (blockEmbedding_succ_mem_maximalCompact (inv_mem longestWeyl_mem_maximalCompact)) (inv_mem longestWeyl_mem_maximalCompact)
  refine ⟨_, mul_mem (inv_mem hP) hπ, fun a => ?_⟩
  have e : gv w (P * finitePlaceEmbedding w ((gv w P)⁻¹ * (up n.le_succ (wl n)⁻¹ * (wl (n + 1))⁻¹))) = up n.le_succ (wl n)⁻¹ * (wl (n + 1))⁻¹ := by
    rw [localComponent_mul_localEmbedding, mul_inv_cancel_left]
  simp only [mul_assoc _ P]
  generalize P * finitePlaceEmbedding w _ = Q at e
  rw [map_mul (gv w), e, localComponent_blockEmbedding_succ, lastRow_blockEmbedding_mul]
  refine ⟨(Bd.bounded_entries_of_mem_integral hπ).lrow', (firstColumnOnLastAxis_longestWeyl_inv.up _).up _, fun t => ?_⟩
  rw [map_mul, GeneralLinearForms.Proofs₂.ZetaIntegralOneSide.blockEmbedding_localEmbedding_comm, mul_assoc, j_conj, e, low_eq, mul_assoc _ Q, map_mul (up _), map_mul (up _), map_inv]
  congr 3
  group
theorem decay (hn : 1 ≤ n) {ϖ} (hϖ : Unif v ϖ) (p : G k (n + 1)) (i : ℕ) :
    Real.exp (lnd (p * finitePlaceEmbedding v (D n (ϖ ^ i)))) ≤ Real.exp (lnd p) * (1 / 2) ^ i := by
  have N1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_div, ← Real.exp_log two_pos, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, logNormDet_mul_diagonal hϖ]
  nlinarith [mul_le_mul_of_nonneg_left (lq v) (i.cast_nonneg (α := ℝ)), mul_nonneg (i.cast_nonneg (α := ℝ)) (lq0 v).le]
theorem logNormDet_blockEmbedding_succ (a : G k n) : lnd (up n.le_succ a) = lnd a := congrArg ln ((reductionTheory_matrix_holds _ (n + 1)).up n _ a).1
theorem growth (g0 : G k (n + 1)) {Φ : G k n → ℂ} (hc : Continuous Φ) {C K : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, ‖Φ a‖ ≤ C * Real.exp (K * (1 + Real.log (hh (up n.le_succ a * g0))))) : ∃ r, HasModerateGrowthOfOrder r Φ := by
  refine ⟨⌈K⌉₊, hc, C * Real.exp ⌈K⌉₊ * (hh (1 : G k 1) * hh g0) ^ ⌈K⌉₊, fun a => (h a).trans ?_⟩
  obtain ⟨h1, h2⟩ := lg (up n.le_succ a * g0)
  have h3 := ((s_GodementJacquet_St_ht k (n + 1)).one (up n.le_succ a)).2.2.2 g0
  have h4 := (s_GodementJacquet_St_ht k n).bl 1 a 1
  rw [GeneralLinearForms.Proofs₂.DualFourierCoefficients.blockDiagonal_one_eq_up] at h4
  have h5 : hh (up n.le_succ a * g0) ≤ hh (1 : G k 1) * hh g0 * hh a := by
    refine h3.trans ((mul_le_mul_of_nonneg_right h4 (zero_le_one.trans (lg g0).1)).trans_eq (by ring))
  rw [mul_assoc, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity))).trans ?_) hC
  rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (one_pos.trans_le h1)]
  gcongr

end GeneralLinearForms.Steinberg.Limit
