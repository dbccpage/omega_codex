import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.SenStatement

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open MvPowerSeries AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def twoVarMonomialValue (t : Fin 2 → ℂ_[p]) (k : Fin 2 →₀ ℕ) : ℂ_[p] := t 0 ^ k 0 * t 1 ^ k 1

def twoVarSeriesTerm (t : Fin 2 → ℂ_[p]) (F : TameKummerData.PadicBivariateSeries p) (k : Fin 2 →₀ ℕ) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (coeff k F) * twoVarMonomialValue t k

def twoVarSeriesSum (t : Fin 2 → ℂ_[p]) (F : TameKummerData.PadicBivariateSeries p) : ℂ_[p] := ∑' k, twoVarSeriesTerm t F k

theorem twoVarMonomialValue_add (t : Fin 2 → ℂ_[p]) (i j : Fin 2 →₀ ℕ) :
    twoVarMonomialValue t (i + j) = twoVarMonomialValue t i * twoVarMonomialValue t j := by
  simp only [twoVarMonomialValue, Finsupp.add_apply, pow_add]
  ring

theorem bd_summable {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) :
    Summable fun k : Fin 2 →₀ ℕ => ‖t 0‖ ^ k 0 * ‖t 1‖ ^ k 1 := by
  let e : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ := Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)
  have hG : Summable fun x : ℕ × ℕ => ‖t 0‖ ^ x.1 * ‖t 1‖ ^ x.2 :=
    Summable.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg _) (ht 0))
      (summable_geometric_of_lt_one (norm_nonneg _) (ht 1))
      (fun _ => pow_nonneg (norm_nonneg _) _) (fun _ => pow_nonneg (norm_nonneg _) _)
  exact (e.summable_iff (f := fun x : ℕ × ℕ => ‖t 0‖ ^ x.1 * ‖t 1‖ ^ x.2)).mpr hG

theorem twoVarSeriesTerm_norm {t : Fin 2 → ℂ_[p]} {F : TameKummerData.PadicBivariateSeries p} (hF : TameKummerData.Integ p F)
    (k : Fin 2 →₀ ℕ) : ‖twoVarSeriesTerm t F k‖ ≤ ‖t 0‖ ^ k 0 * ‖t 1‖ ^ k 1 := by
  rw [twoVarSeriesTerm, twoVarMonomialValue, norm_mul, norm_algebraMap', norm_mul, norm_pow, norm_pow]
  calc ‖coeff k F‖ * (‖t 0‖ ^ k 0 * ‖t 1‖ ^ k 1) ≤ 1 * (‖t 0‖ ^ k 0 * ‖t 1‖ ^ k 1) := by
        gcongr; exact hF k
    _ = _ := one_mul _

theorem summable_norm_twoVarSeriesTerm {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {F : TameKummerData.PadicBivariateSeries p}
    (hF : TameKummerData.Integ p F) : Summable fun k => ‖twoVarSeriesTerm t F k‖ :=
  (bd_summable ht).of_nonneg_of_le (fun _ => norm_nonneg _) (twoVarSeriesTerm_norm hF)

theorem summable_twoVarSeriesTerm {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {F : TameKummerData.PadicBivariateSeries p}
    (hF : TameKummerData.Integ p F) : Summable fun k => twoVarSeriesTerm t F k :=
  (summable_norm_twoVarSeriesTerm ht hF).of_norm

theorem twoVarSeriesSum_zero (t : Fin 2 → ℂ_[p]) : twoVarSeriesSum t (0 : TameKummerData.PadicBivariateSeries p) = 0 := by
  simp [twoVarSeriesSum, twoVarSeriesTerm]

theorem twoVarSeriesSum_add {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {F G : TameKummerData.PadicBivariateSeries p}
    (hF : TameKummerData.Integ p F) (hG : TameKummerData.Integ p G) :
    twoVarSeriesSum t (F + G) = twoVarSeriesSum t F + twoVarSeriesSum t G := by
  unfold twoVarSeriesSum
  rw [← (summable_twoVarSeriesTerm ht hF).tsum_add (summable_twoVarSeriesTerm ht hG)]
  refine tsum_congr fun k => ?_
  simp only [twoVarSeriesTerm, map_add, add_mul]

theorem twoVarSeriesSum_sub {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {F G : TameKummerData.PadicBivariateSeries p}
    (hF : TameKummerData.Integ p F) (hG : TameKummerData.Integ p G) :
    twoVarSeriesSum t (F - G) = twoVarSeriesSum t F - twoVarSeriesSum t G := by
  unfold twoVarSeriesSum
  rw [← (summable_twoVarSeriesTerm ht hF).tsum_sub (summable_twoVarSeriesTerm ht hG)]
  refine tsum_congr fun k => ?_
  simp only [twoVarSeriesTerm, map_sub, sub_mul]

theorem twoVarSeriesSum_mul {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {F G : TameKummerData.PadicBivariateSeries p}
    (hF : TameKummerData.Integ p F) (hG : TameKummerData.Integ p G) :
    twoVarSeriesSum t (F * G) = twoVarSeriesSum t F * twoVarSeriesSum t G := by
  unfold twoVarSeriesSum
  rw [(summable_twoVarSeriesTerm ht hF).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_twoVarSeriesTerm ht hG)
    (summable_mul_of_summable_norm (summable_norm_twoVarSeriesTerm ht hF) (summable_norm_twoVarSeriesTerm ht hG))]
  refine tsum_congr fun k => ?_
  rw [twoVarSeriesTerm, coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hkl' : kl.1 + kl.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [twoVarSeriesTerm, twoVarSeriesTerm, ← hkl', twoVarMonomialValue_add, map_mul]
  ring

theorem twoVarSeriesSum_one (t : Fin 2 → ℂ_[p]) : twoVarSeriesSum t (1 : TameKummerData.PadicBivariateSeries p) = 1 := by
  unfold twoVarSeriesSum
  rw [tsum_eq_single 0]
  · simp [twoVarSeriesTerm, twoVarMonomialValue, coeff_one]
  · intro k hk
    simp [twoVarSeriesTerm, coeff_one, hk]

theorem twoVarSeriesSum_X (t : Fin 2 → ℂ_[p]) (i : Fin 2) : twoVarSeriesSum t (X i : TameKummerData.PadicBivariateSeries p) = t i := by
  unfold twoVarSeriesSum
  rw [tsum_eq_single (Finsupp.single i 1)]
  · simp only [twoVarSeriesTerm, twoVarMonomialValue, coeff_X, if_true, map_one, one_mul]
    fin_cases i <;> simp
  · intro k hk
    simp [twoVarSeriesTerm, coeff_X, hk]

theorem twoVarSeriesSum_pow {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {F : TameKummerData.PadicBivariateSeries p}
    (hF : TameKummerData.Integ p F) (n : ℕ) : twoVarSeriesSum t (F ^ n) = twoVarSeriesSum t F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, twoVarSeriesSum_one]
  | succ n ih => rw [pow_succ, twoVarSeriesSum_mul ht (TameKummerData.d_integ_pow hF n) hF, ih, pow_succ]

theorem integ_two_var_coordinate_series (i : Fin 2) : TameKummerData.Integ p (TameKummerData.B4T p i) :=
  TameKummerData.d_integ_add TameKummerData.d_integ_one (TameKummerData.d_integ_X i)

theorem twoVarSeriesSum_T {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) (i : Fin 2) :
    twoVarSeriesSum t (TameKummerData.B4T p i) = 1 + t i := by
  rw [TameKummerData.B4T, twoVarSeriesSum_add ht TameKummerData.d_integ_one (TameKummerData.d_integ_X i), twoVarSeriesSum_one, twoVarSeriesSum_X]

theorem twoVarSeriesSum_J {t : Fin 2 → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {m : ℕ}
    (hξ : ∀ i, (1 + t i) ^ (p ^ m) = 1) {S : TameKummerData.PadicBivariateSeries p} (hS : TameKummerData.InJ p m S) :
    twoVarSeriesSum t S = 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hS
  have hT : ∀ i, TameKummerData.Integ p (TameKummerData.B4T p i ^ (p ^ m) - 1) := fun i =>
    TameKummerData.d_integ_sub (TameKummerData.d_integ_pow (integ_two_var_coordinate_series i) _) TameKummerData.d_integ_one
  have hz : ∀ i, twoVarSeriesSum t (TameKummerData.B4T p i ^ (p ^ m) - 1) = 0 := fun i => by
    rw [twoVarSeriesSum_sub ht (TameKummerData.d_integ_pow (integ_two_var_coordinate_series i) _) TameKummerData.d_integ_one,
      twoVarSeriesSum_pow ht (integ_two_var_coordinate_series i), twoVarSeriesSum_T ht, hξ, twoVarSeriesSum_one, sub_self]
  rw [twoVarSeriesSum_add ht (TameKummerData.d_integ_mul ha (hT 0)) (TameKummerData.d_integ_mul hb (hT 1)),
    twoVarSeriesSum_mul ht ha (hT 0), twoVarSeriesSum_mul ht hb (hT 1), hz, hz, mul_zero, mul_zero, add_zero]

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₄ {ξ : ℂ_[p]} {n : ℕ} (h : ξ ^ (p ^ n) = 1) : ‖ξ - 1‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have hN : 0 < p ^ n := pow_pos hp.pos n
  have hξ : ‖ξ‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  set t := ξ - 1 with ht
  clear_value t
  have ht1 : ‖t‖ ≤ 1 := by
    calc ‖t‖ = ‖ξ + (-1)‖ := by rw [ht, sub_eq_add_neg]
      _ ≤ max ‖ξ‖ ‖(-1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max ξ (-1)
      _ = 1 := by rw [hξ, norm_neg, norm_one, max_self]
  obtain ⟨M, hM⟩ : ∃ M, p ^ n = M + 1 := ⟨p ^ n - 1, by omega⟩
  have hexp := add_pow t (1 : ℂ_[p]) (p ^ n)
  rw [show t + 1 = ξ by rw [ht]; ring, h, hM, Finset.sum_range_succ, Finset.sum_range_succ'] at hexp
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.choose_self] at hexp
  have hmid : ‖∑ k ∈ Finset.range M, t ^ (k + 1) * ((M + 1).choose (k + 1) : ℂ_[p])‖ ≤
      (p : ℝ)⁻¹ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    rw [Finset.mem_range] at hk
    obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_pow hp (k := k + 1) (n := n) (by omega) (by omega)
    rw [← hM, hq, Nat.cast_mul, norm_mul, norm_mul, norm_pow, (rankOneBaseCp p).norm_p]
    have h1 : ‖t‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) ht1
    have h2 : ‖((q : ℕ) : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] q
    have h3 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    calc ‖t‖ ^ (k + 1) * ((p : ℝ)⁻¹ * ‖((q : ℕ) : ℂ_[p])‖) ≤ 1 * ((p : ℝ)⁻¹ * 1) := by
          gcongr
      _ = (p : ℝ)⁻¹ := by ring
  have htN : t ^ (M + 1) =
      -∑ k ∈ Finset.range M, t ^ (k + 1) * ((M + 1).choose (k + 1) : ℂ_[p]) := by
    linear_combination (-1 : ℂ_[p]) * hexp
  have hlt : ‖t‖ ^ (M + 1) < 1 := by
    rw [← norm_pow, htN, norm_neg]
    exact hmid.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  by_contra hc
  exact absurd (one_le_pow₀ (not_lt.mp hc) : 1 ≤ ‖t‖ ^ (M + 1)) (not_le.mpr hlt)

theorem rankOneBaseCp_iota_eq_algebraMap (a : ℤ_[p]) :
    (rankOneBaseCp p).ι a = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) := by
  have hc : Continuous fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) :=
    (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have h := PadicInt.denseRange_natCast.equalizer (rankOneBaseCp p).ι_cont hc
    (funext fun n => by simp)
  exact congrFun h a

theorem norm_rankOneBaseCp_iota_le_one₂ (a : ℤ_[p]) : ‖(rankOneBaseCp p).ι a‖ ≤ 1 := by
  rw [rankOneBaseCp_iota_eq_algebraMap, norm_algebraMap']
  exact PadicInt.norm_le_one a

theorem integ_mapSeriesToPadic (r : padicIntPowerSeriesTwo p) : TameKummerData.Integ p (TameKummerData.mapSeriesToPadic r) := fun k => by
  rw [TameKummerData.mapSeriesToPadic, coeff_map]
  exact PadicInt.norm_le_one _

theorem shiftedEval_eq_twoVarSeriesSum (ξ : Fin 2 → ℂ_[p]) (r : padicIntPowerSeriesTwo p) :
    shiftedEval p ξ r = twoVarSeriesSum (fun i => ξ i - 1) (TameKummerData.mapSeriesToPadic r) := by
  unfold shiftedEval twoVarSeriesSum
  refine tsum_congr fun k => ?_
  simp only [twoVarSeriesTerm, twoVarMonomialValue, TameKummerData.mapSeriesToPadic, coeff_map, rankOneBaseCp_iota_eq_algebraMap]
  ring

theorem shiftedEval_C (ξ : Fin 2 → ℂ_[p]) (a : ℤ_[p]) :
    shiftedEval p ξ (MvPowerSeries.C a : padicIntPowerSeriesTwo p) = (rankOneBaseCp p).ι a := by
  unfold shiftedEval
  rw [tsum_eq_single 0]
  · simp [coeff_C]
  · intro k hk
    simp [coeff_C, hk]

theorem shiftedEval_X₂ (ξ : Fin 2 → ℂ_[p]) (i : Fin 2) : shiftedEval p ξ (X i : padicIntPowerSeriesTwo p) = ξ i - 1 := by
  unfold shiftedEval
  rw [tsum_eq_single (Finsupp.single i 1)]
  · simp only [coeff_X, if_true, map_one, one_mul]
    fin_cases i <;> simp
  · intro k hk
    simp [coeff_X, hk]

theorem shiftedEval_one₂ (ξ : Fin 2 → ℂ_[p]) : shiftedEval p ξ (1 : padicIntPowerSeriesTwo p) = 1 := by
  have h := shiftedEval_C ξ (1 : ℤ_[p])
  rwa [map_one, map_one] at h

theorem shiftedEval_zero (ξ : Fin 2 → ℂ_[p]) : shiftedEval p ξ (0 : padicIntPowerSeriesTwo p) = 0 := by
  simp [shiftedEval]

variable {ξ : Fin 2 → ℂ_[p]}

def shiftedEvalRingHom (hξ : ∀ i, ‖ξ i - 1‖ < 1) : padicIntPowerSeriesTwo p →+* ℂ_[p] where
  toFun := shiftedEval p ξ
  map_one' := by rw [shiftedEval_eq_twoVarSeriesSum, map_one, twoVarSeriesSum_one]
  map_mul' r s := by
    rw [shiftedEval_eq_twoVarSeriesSum, shiftedEval_eq_twoVarSeriesSum, shiftedEval_eq_twoVarSeriesSum, map_mul,
      twoVarSeriesSum_mul hξ (integ_mapSeriesToPadic r) (integ_mapSeriesToPadic s)]
  map_zero' := by rw [shiftedEval_eq_twoVarSeriesSum, map_zero, twoVarSeriesSum_zero]
  map_add' r s := by
    rw [shiftedEval_eq_twoVarSeriesSum, shiftedEval_eq_twoVarSeriesSum, shiftedEval_eq_twoVarSeriesSum, map_add,
      twoVarSeriesSum_add hξ (integ_mapSeriesToPadic r) (integ_mapSeriesToPadic s)]

theorem shiftedEvalRingHom_coe (hξ : ∀ i, ‖ξ i - 1‖ < 1) : ⇑(shiftedEvalRingHom hξ) = shiftedEval p ξ := rfl

theorem shiftedEvalRingHom_apply (hξ : ∀ i, ‖ξ i - 1‖ < 1) (r : padicIntPowerSeriesTwo p) :
    shiftedEvalRingHom hξ r = shiftedEval p ξ r := rfl

theorem shiftedEval_add (hξ : ∀ i, ‖ξ i - 1‖ < 1) (r s : padicIntPowerSeriesTwo p) :
    shiftedEval p ξ (r + s) = shiftedEval p ξ r + shiftedEval p ξ s :=
  map_add (shiftedEvalRingHom hξ) r s

theorem shiftedEval_mul (hξ : ∀ i, ‖ξ i - 1‖ < 1) (r s : padicIntPowerSeriesTwo p) :
    shiftedEval p ξ (r * s) = shiftedEval p ξ r * shiftedEval p ξ s :=
  map_mul (shiftedEvalRingHom hξ) r s

theorem shiftedEval_sub (hξ : ∀ i, ‖ξ i - 1‖ < 1) (r s : padicIntPowerSeriesTwo p) :
    shiftedEval p ξ (r - s) = shiftedEval p ξ r - shiftedEval p ξ s :=
  map_sub (shiftedEvalRingHom hξ) r s

theorem continuous_shiftedEval (hξ : ∀ i, ‖ξ i - 1‖ < 1) {β : Type*} [TopologicalSpace β]
    (f : β → padicIntPowerSeriesTwo p) (hf : ∀ k, Continuous fun b => coeff k (f b)) :
    Continuous fun b => shiftedEval p ξ (f b) := by
  unfold shiftedEval
  refine continuous_tsum (u := fun k : Fin 2 →₀ ℕ => ‖ξ 0 - 1‖ ^ k 0 * ‖ξ 1 - 1‖ ^ k 1)
    (fun k => (((rankOneBaseCp p).ι_cont.comp (hf k)).mul continuous_const).mul continuous_const)
    (bd_summable (t := fun i => ξ i - 1) hξ) fun k b => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
  calc ‖(rankOneBaseCp p).ι (coeff k (f b))‖ * (‖ξ 0 - 1‖ ^ k 0 * ‖ξ 1 - 1‖ ^ k 1)
      ≤ 1 * (‖ξ 0 - 1‖ ^ k 0 * ‖ξ 1 - 1‖ ^ k 1) := by gcongr; exact norm_rankOneBaseCp_iota_le_one₂ _
    _ = _ := one_mul _

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
