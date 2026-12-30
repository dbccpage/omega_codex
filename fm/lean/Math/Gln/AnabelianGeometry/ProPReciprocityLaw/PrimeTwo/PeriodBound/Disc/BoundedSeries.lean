import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc

open Filter Topology MvPowerSeries MumfordTateTateForms.LG

variable {E : Type} [NormedField E] {n : ℕ} {r r' M : ℝ} {f f' : MvPowerSeries (Fin n) E} {x : Fin n → E}

def IsBounded (r : ℝ) (f : MvPowerSeries (Fin n) E) : Prop := ∃ M : ℝ, ∀ d, ‖f.coeff d‖ * r ^ d.degree ≤ M

theorem bound_nonneg (h : ∀ d, ‖f.coeff d‖ * r ^ d.degree ≤ M) : 0 ≤ M :=
  le_trans (by simp) (h 0)

theorem IsBounded.mono (h : IsBounded r f) (h₀ : 0 ≤ r') (le : r' ≤ r) : IsBounded r' f :=
  h.imp fun _ h d => le_trans (by gcongr) (h d)

theorem isBounded_monomial (d : Fin n →₀ ℕ) (c : E) : IsBounded r (monomial d c) := by
  refine ⟨max (‖c‖ * r ^ d.degree) 0, fun e => ?_⟩
  rw [coeff_monomial]
  split_ifs with h <;> simp [h]

theorem isBounded_C (c : E) : IsBounded r (C c : MvPowerSeries (Fin n) E) := isBounded_monomial 0 c

theorem IsBounded.add (hr : 0 ≤ r) (h : IsBounded r f) (h' : IsBounded r f') : IsBounded r (f + f') := by
  obtain ⟨M, h⟩ := h
  obtain ⟨M', h'⟩ := h'
  refine ⟨M + M', fun d => le_trans ?_ (add_le_add (h d) (h' d))⟩
  rw [← add_mul, map_add]
  gcongr
  exact norm_add_le _ _

theorem norm_monomial_le (x : Fin n → E) (d : Fin n →₀ ℕ) : ‖∏ i, x i ^ d i‖ ≤ ‖x‖ ^ d.degree := by
  rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  gcongr
  exact norm_le_pi_norm x i

theorem norm_term_le (hr : 0 < r) (h : ∀ d, ‖f.coeff d‖ * r ^ d.degree ≤ M) (x : Fin n → E) (d) :
    ‖f.coeff d * ∏ i, x i ^ d i‖ ≤ M * (‖x‖ / r) ^ d.degree := by
  have := bound_nonneg h
  rw [norm_mul, div_pow, mul_div_assoc', mul_div_right_comm]
  gcongr
  exacts [(le_div_iff₀ (by positivity)).2 (h d), norm_monomial_le x d]

theorem tendsto_ratio_pow (hx : ‖x‖ < r) :
    Tendsto (fun d : Fin n →₀ ℕ => (‖x‖ / r) ^ d.degree) cofinite (𝓝 0) :=
  have hr := (norm_nonneg x).trans_lt hx
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr).2 hx)).comp tendsto_finsupp_degree_cofinite_atTop₂

variable [IsUltrametricDist E]

theorem IsBounded.mul (hr : 0 < r) (h : IsBounded r f) (h' : IsBounded r f') : IsBounded r (f * f') := by
  obtain ⟨M, h⟩ := h
  obtain ⟨M', h'⟩ := h'
  have := bound_nonneg h
  have := bound_nonneg h'
  refine ⟨M * M', fun d => ?_⟩
  rw [← le_div_iff₀ (by positivity), coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a ha => ?_
  rw [le_div_iff₀ (by positivity), ← Finset.HasAntidiagonal.mem_antidiagonal.1 ha, map_add, pow_add, norm_mul,
    mul_mul_mul_comm]
  exact mul_le_mul (h _) (h' _) (by positivity) ‹_›

theorem norm_seriesSum_le (h : ∀ d, ‖f.coeff d‖ * r ^ d.degree ≤ M) (hx : ‖x‖ < r) : ‖sm x f‖ ≤ M :=
  have hr := (norm_nonneg x).trans_lt hx
  IsUltrametricDist.norm_tsum_le_of_forall_le fun d => (norm_term_le hr h x d).trans
    (mul_le_of_le_one_right (bound_nonneg h) (pow_le_one₀ (by positivity) ((div_le_one hr).2 hx.le)))

variable [CompleteSpace E]

theorem IsBounded.summable (h : IsBounded r f) (hx : ‖x‖ < r) :
    Summable fun d : Fin n →₀ ℕ => f.coeff d * ∏ i, x i ^ d i := by
  obtain ⟨M, h⟩ := h
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm
    (norm_term_le ((norm_nonneg x).trans_lt hx) h x) (mul_zero M ▸ (tendsto_ratio_pow hx).const_mul M))

theorem IsBounded.seriesSum_add (h : IsBounded r f) (h' : IsBounded r f') (hx : ‖x‖ < r) :
    sm x (f + f') = sm x f + sm x f' := by
  simp only [sm, map_add, add_mul]
  exact (h.summable hx).tsum_add (h'.summable hx)

theorem IsBounded.seriesSum_mul (h : IsBounded r f) (h' : IsBounded r f') (hx : ‖x‖ < r) :
    sm x (f * f') = sm x f * sm x f' := by
  have key (u v : (Fin n →₀ ℕ) → E) (hu : Summable u) (hv : Summable v) :=
    hu.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv (summable_prod_mul_of_summable hu hv)
  rw [sm, sm, sm, key _ _ (h.summable hx) (h'.summable hx)]
  exact tsum_congr fun d => coeff_mul_monomial_eq_sum_antidiagonal d

theorem norm_seriesSum_sub_le_schwarz (h : ∀ d, ‖f.coeff d‖ * r ^ d.degree ≤ M) (hx : ‖x‖ < r) :
    ‖sm x f - f.coeff 0‖ ≤ M * (‖x‖ / r) := by
  have hr := (norm_nonneg x).trans_lt hx
  have := bound_nonneg h
  rw [sm, (IsBounded.summable ⟨M, h⟩ hx).tsum_eq_add_tsum_ite 0]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_
  split_ifs with hd
  · rw [norm_zero]; positivity
  · exact (norm_term_le hr h x d).trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
      ((div_le_one hr).2 hx.le) (mt (Finsupp.degree_eq_zero_iff d).1 hd)) this)

theorem IsBounded.tendsto_seriesSum_nhds_zero (h : IsBounded r f) (hr : 0 < r) : Tendsto (sm · f) (𝓝 0) (𝓝 (f.coeff 0)) := by
  obtain ⟨M, h⟩ := h
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' ((tendsto_norm_zero.eventually_lt_const hr).mono fun _ => norm_seriesSum_sub_le_schwarz h)
    (by simpa using ((tendsto_norm_zero (E := Fin n → E)).div_const r).const_mul M)

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc
