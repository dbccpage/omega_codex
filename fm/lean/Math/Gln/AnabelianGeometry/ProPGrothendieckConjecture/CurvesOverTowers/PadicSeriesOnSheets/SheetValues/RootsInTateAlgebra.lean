import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.TateAlgebra.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PowerSeries Topology
variable {p : ℕ} [hp : Fact p.Prime] {f g : ℂ_[p]⟦X⟧} {T x y : ℂ_[p]}
def seriesHasValueAt (f : ℂ_[p]⟦X⟧) (T x : ℂ_[p]) : Prop := HasSum (fun n => coeff n f * T ^ n) x
theorem summable_of_tendsto_cofinite_zero_padicComplex {I : Type} {a : I → ℂ_[p]} (h : Tendsto a cofinite (𝓝 0)) : Summable a := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h
theorem seriesHasValueAt.add (a : seriesHasValueAt f T x) (b : seriesHasValueAt g T y) : seriesHasValueAt (f + g) T (x + y) := by simpa [seriesHasValueAt, add_mul] using HasSum.add a b
theorem seriesHasValueAt.mul (a : seriesHasValueAt f T x) (b : seriesHasValueAt g T y) : seriesHasValueAt (f * g) T (x * y) :=
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 (a.mul_of_nonarchimedean b)).sigma fun _ => hasSum_fintype _).congr_fun fun n => by
    rw [coeff_mul, Finset.sum_mul, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun i _ => (congrArg (fun m => _ * T ^ m) (Finset.HasAntidiagonal.mem_antidiagonal.1 i.2).symm).trans (by simp [pow_add]; ring)
theorem seriesHasValueAt_C (c T : ℂ_[p]) : seriesHasValueAt (C c) T c := by simpa [seriesHasValueAt] using hasSum_single (f := fun n => coeff n (C c) * T ^ n) 0 fun n o => by simp [coeff_C, o]
theorem seriesHasValueAt.pow (a : seriesHasValueAt f T x) (n : ℕ) : seriesHasValueAt (f ^ n) T (x ^ n) := n.rec (by simpa using seriesHasValueAt_C 1 T) fun n i => by rw [pow_succ, pow_succ]; exact i.mul a
theorem seriesHasValueAt_sum {I : Type} (s : Finset I) {f : I → ℂ_[p]⟦X⟧} {x : I → ℂ_[p]} (h : ∀ i ∈ s, seriesHasValueAt (f i) T (x i)) : seriesHasValueAt (∑ i ∈ s, f i) T (∑ i ∈ s, x i) := by
  simpa [seriesHasValueAt, Finset.sum_mul] using hasSum_sum h
theorem seriesHasValueAt_ser_of_mem_Ta (h : f ∈ TateSubalgebra p) (n : ‖T‖ ≤ 1) : seriesHasValueAt f T (ser (coeff · f) T) := (summable_mul_pow_of_tendsto_zero h n).hasSum
theorem eq_zero_of_frequently_seriesHasValueAt_zero (h : ∃ᶠ T in 𝓝[≠] 0, seriesHasValueAt f T 0) : f = 0 := by
  obtain ⟨S, a, S0⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨M, -, m⟩ := (Metric.isBounded_range_of_tendsto _ a.summable.tendsto_atTop_zero).exists_pos_norm_le
  have s0 : 0 < ‖S‖ := norm_pos_iff.2 S0
  ext n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have t : Tendsto (fun T : ℂ_[p] => M * (‖T‖ / ‖S‖) / ‖S‖ ^ n) (𝓝[≠] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 (ge_of_tendsto_of_frequently t ((h.and_eventually (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 s0)))).mono fun T ⟨b, T0, l⟩ => ?_))
  have t0 : 0 < ‖T‖ := norm_pos_iff.2 T0
  have q := (div_le_one s0).2 (mem_closedBall_zero_iff.1 l)
  have e := b.summable.tsum_eq_add_tsum_ite n
  rw [b.tsum_eq, eq_comm, add_eq_zero_iff_eq_neg] at e
  have := (congrArg norm e).trans_le ((norm_neg _).trans_le (IsUltrametricDist.norm_tsum_le_of_forall_le (C := M * (‖T‖ / ‖S‖) ^ (n + 1)) fun j => by
    have M0 := (norm_nonneg _).trans (m _ ⟨0, rfl⟩)
    rcases lt_trichotomy j n with o | o | o
    · simpa [o.ne, show coeff j f = 0 from ih j o] using by positivity
    · simpa [o] using by positivity
    rw [if_neg o.ne', show coeff j f * T ^ j = coeff j f * S ^ j * (T / S) ^ j by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (norm_pos_iff.1 s0)], norm_mul, norm_pow, norm_div]
    exact mul_le_mul (m _ ⟨j, rfl⟩) (pow_le_pow_of_le_one (by positivity) q o) (by positivity) M0))
  rw [norm_mul, norm_pow] at this
  refine le_of_mul_le_mul_right (this.trans_eq ?_) (pow_pos t0 n)
  rw [pow_succ, div_pow]; field_simp
def expansionCoeffAt (a : ℕ → ℂ_[p]) (z : ℂ_[p]) (n : ℕ) : ℂ_[p] := ser (fun k => ((k + n).choose n : ℕ) * a (k + n)) z
theorem seriesHasValueAt_expansionCoeffAt {a : ℕ → ℂ_[p]} {R : ℝ} (R0 : 0 < R) (h : Tendsto (fun k => ‖a k‖ * R ^ k) atTop (𝓝 0)) {z : ℂ_[p]} (n : ‖z‖ ≤ R) (m : ‖y‖ ≤ R) : seriesHasValueAt (mk (expansionCoeffAt a z)) y (ser a (z + y)) := by
  let F : ℕ × ℕ → ℂ_[p] := fun q => ((q.2 + q.1).choose q.1 : ℕ) * a (q.2 + q.1) * z ^ q.2 * y ^ q.1
  have s : Summable F := summable_of_tendsto_cofinite_zero_padicComplex (squeeze_zero_norm (fun q => ?_) (h.comp (show Tendsto (fun q : ℕ × ℕ => q.2 + q.1) cofinite atTop from tendsto_atTop.2 fun N =>
    ((Set.finite_lt_nat N).prod (Set.finite_lt_nat N)).subset fun q (o : ¬ N ≤ _) => ⟨show _ < N by omega, show _ < N by omega⟩)))
  · rw [show ser a (z + y) = _ from (((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 s.hasSum).sigma fun _ => hasSum_fintype _).congr_fun fun n => by
      rw [add_comm z, (Commute.all y z).add_pow', Finset.mul_sum, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun i _ => by simp [F, add_comm i.1.2, Finset.HasAntidiagonal.mem_antidiagonal.1 i.2]; ring).tsum_eq]
    refine s.hasSum.prod_fiberwise fun n => ?_
    rw [coeff_mk]
    by_cases o : y ^ n = 0
    · simp [F, o]
    have u := s.prod_factor n
    simp only [F] at u ⊢
    exact ((summable_mul_right_iff o).1 u).hasSum.mul_right _
  simp only [F, norm_mul, norm_pow, Function.comp, pow_add, mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (by gcongr)
theorem seriesHasValueAt_rescale {ρ : ℂ_[p]} (h : seriesHasValueAt f (ρ * T) x) : seriesHasValueAt (rescale ρ f) T x := HasSum.congr_fun h fun n => by rw [coeff_rescale, mul_pow]; ring
theorem exists_mem_Ta_seriesHasValueAt_affine {a : ℕ → ℂ_[p]} (h : Tendsto a atTop (𝓝 0)) {α β : ℂ_[p]} (u : ‖α‖ ≤ 1) (v : ‖β‖ ≤ 1) : ∃ f ∈ TateSubalgebra p, ∀ T, ‖T‖ ≤ 1 → seriesHasValueAt f T (ser a (β + α * T)) := by
  have k := fun y => seriesHasValueAt_expansionCoeffAt (y := y) one_pos (by simpa using h.norm) v
  exact ⟨rescale α (mk (expansionCoeffAt a β)), by simpa [TateSubalgebra, mul_comm] using (k α u).summable.tendsto_atTop_zero, fun T n => seriesHasValueAt_rescale (k _ ((norm_mul_le_of_norm_le_one u).trans n))⟩
theorem tendsto_norm_mul_shift_coeff_mul_pow {φ : ℕ → ℂ_[p]} {R : ℝ} (R0 : 0 < R) (h : Bd φ R) (j : ℕ) (c : ℕ → ℕ) : Tendsto (fun k => ‖c k * φ (k + j)‖ * R ^ k) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one_real (p := p))).const_mul ((p * R) ^ j)⁻¹)
  have := h.2 (k + j)
  have q := one_lt_prime_real₃ (p := p)
  rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ this
  rw [pow_add, mul_pow _ R k, mul_assoc]
  exact mul_le_mul (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)) (by ring_nf; rfl) (by positivity) (norm_nonneg _)
theorem seriesHasValueAt_mk_dv {φ : ℕ → ℂ_[p]} {R : ℝ} (R0 : 0 < R) (h : Bd φ R) {z : ℂ_[p]} (n : ‖z‖ ≤ R) (m : ‖y‖ ≤ R) (o : z + y ≠ 0) : seriesHasValueAt (mk (dv φ z)) y (ser (th φ) (z + y) / (z + y)) := by
  convert seriesHasValueAt_expansionCoeffAt R0 (tendsto_norm_mul_shift_coeff_mul_pow R0 h 1 (· + 1)) n m using 2
  · refine funext fun j => congrArg (ser · z) (funext fun k => ?_)
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm (j + 1), ← Nat.add_one_mul_choose_eq, mul_comm (_ + 1)]
  rw [div_eq_iff o, ser, (summable_coeff_mul_pow_of_bound (Bd_th h R0.le) (norm_add_le_of_norm_le_ultrametric₂ n m)).tsum_eq_zero_add, ser, ← tsum_mul_right]
  simp [th, pow_succ, mul_assoc]
def expSqSeries (c : ℂ_[p]) : ℂ_[p]⟦X⟧ := mk fun n => if Even n then c ^ (n / 2) / (n / 2).factorial else 0
theorem hasSum_exp_of_norm_le_inv_prime (p2 : p ≠ 2) (h : ‖x‖ ≤ (p : ℝ)⁻¹) : HasSum (fun n => x ^ n / n.factorial) (exp x) := ((ex_holds₂ p ℂ_[p] p2 norm_one.le).1 x x h h).1.congr_fun fun n => by simp [Algebra.smul_def, div_eq_inv_mul]
theorem exp_add_of_norm_le_inv_p (p2 : p ≠ 2) (h : ‖x‖ ≤ (p : ℝ)⁻¹) (k : ‖y‖ ≤ (p : ℝ)⁻¹) : exp (x + y) = exp x * exp y := ((ex_holds₂ p ℂ_[p] p2 norm_one.le).1 x y h k).2.2 (.all _ _)
theorem seriesHasValueAt_expSqSeries (p2 : p ≠ 2) {c : ℂ_[p]} (h : ‖c * T ^ 2‖ ≤ (p : ℝ)⁻¹) : seriesHasValueAt (expSqSeries c) T (exp (c * T ^ 2)) :=
  ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff fun n o => by simp [expSqSeries, show ¬ Even n from fun ⟨k, e⟩ => o ⟨k, by simp only; omega⟩]).1 ((hasSum_exp_of_norm_le_inv_prime p2 h).congr_fun fun n => by simp [expSqSeries, mul_pow, pow_mul]; ring)
theorem Nb_of_values_bounded_on_dense (h : f ∈ TateSubalgebra p) {ε : ℝ} {D : Set ℂ_[p]} (d : Dense D) (k : ∀ T ∈ D, ‖T‖ ≤ 1 → ∀ x, seriesHasValueAt f T x → ‖x‖ ≤ ε) (e : 0 < ε) : HasCoeffNormBound f ε := by
  obtain ⟨M, M0, m⟩ := exists_Nb_of_mem_Ta h
  refine fun i => (congrArg norm (sub_zero _).symm).trans_le (norm_coeff_sub_le_of_ser_sub_le (a' := 0) h tendsto_const_nhds (fun z n => ?_) i)
  rw [show ser 0 (z : ℂ_[p]) = 0 by simp [ser], sub_zero]
  obtain ⟨T, t, l⟩ := d.exists_dist_lt (z : ℂ_[p]) (lt_min one_pos (div_pos e M0))
  rw [lt_min_iff, dist_eq_norm] at l
  have n' : ‖(z : ℂ_[p])‖ ≤ 1 := (norm_algebraMap' ℂ_[p] z).trans_le n
  have u : ‖T‖ ≤ 1 := sub_sub_cancel (z : ℂ_[p]) T ▸ ultrametric_norm_sub_le₂ n' l.1.le
  rw [← sub_add_cancel (ser _ _) (ser (coeff · f) T)]
  refine norm_add_le_of_norm_le_ultrametric₂ ?_ (k T t u _ (seriesHasValueAt_ser_of_mem_Ta h u))
  rw [← ((seriesHasValueAt_ser_of_mem_Ta h n').sub (seriesHasValueAt_ser_of_mem_Ta h u)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
  rw [← mul_sub, norm_mul, ← mul_div_cancel₀ ε M0.ne']
  exact mul_le_mul (m j) ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.norm_pow_sub_pow_le_of_norm_le_one n' u j).trans l.2.le) (norm_nonneg _) M0.le
theorem exists_mem_Ta_pow_eq (p2 : p ≠ 2) (h : f ∈ TateSubalgebra p) {N : ℕ} (N0 : N ≠ 0) (o : constantCoeff f = 1) (b : HasCoeffNormBound (f - 1) (‖(N : ℂ_[p])‖ * (p : ℝ)⁻¹)) : ∃ k ∈ TateSubalgebra p, k ^ N = f := by
  have N' : (N : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 N0
  have n1 : ‖(N : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have c : constantCoeff (f - 1) = 0 := by simp [o]
  have s := HasSubst.of_constantCoeff_zero' c
  refine ⟨(PowerSeries.binomialSeries ℂ_[p] (N : ℂ_[p])⁻¹).subst (f - 1), NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_, ?_⟩
  · obtain ⟨D, d⟩ := eventually_atTop.1 (NormedAddGroup.tendsto_nhds_zero.1 (hasSum_exp_of_norm_le_inv_prime p2 (x := p) padicComplex_norm_prime₄.le).summable.tendsto_atTop_zero _ (half_pos e))
    filter_upwards [(eventually_all_finset (Finset.range D)).2 fun j _ => NormedAddGroup.tendsto_nhds_zero.1 ((TateSubalgebra p).smul_mem (pow_mem (sub_mem h (one_mem _)) j) (Ring.choose (N : ℂ_[p])⁻¹ j)) _ (half_pos e)] with n k
    rw [coeff_subst' s, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) fun j o => by
      by_contra q
      exact o (by beta_reduce; rw [coeff_of_lt_order n ((Nat.cast_lt.2 (by simpa using q)).trans_le (le_order_pow_of_constantCoeff_eq_zero j c)), smul_zero])]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos e).le fun j _ => ?_).trans_lt (half_lt_self e)
    rw [binomialSeries_coeff, smul_eq_mul _ 1, mul_one]
    refine (lt_or_ge j D).elim (fun o => (k j (Finset.mem_range.2 o)).le) fun o => le_trans ?_ (d j o).le
    have u : ∀ j, ‖(descPochhammer ℤ j).smeval (N : ℂ_[p])⁻¹‖ * ‖(N : ℂ_[p])‖ ^ j ≤ 1 := fun j => by
      induction j with
      | zero => simp
      | succ j i =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, norm_mul, pow_succ, mul_mul_mul_comm, ← norm_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, sub_mul, inv_mul_cancel₀ N']
        exact mul_le_one₀ i (norm_nonneg _) (ultrametric_norm_sub_le₂ norm_one.le ((norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)).trans n1))
    rw [Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_div, norm_pow, padicComplex_norm_prime₄, div_eq_inv_mul, norm_inv, mul_assoc]
    gcongr
    refine (mul_le_mul_of_nonneg_left (b.pow j n) (norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (u j)
  have : ∀ n : ℕ, PowerSeries.binomialSeries ℂ_[p] (N : ℂ_[p])⁻¹ ^ n = PowerSeries.binomialSeries ℂ_[p] (n * (N : ℂ_[p])⁻¹) := fun n => n.rec (by simp) fun n i => by rw [pow_succ, i, ← binomialSeries_add, Nat.cast_succ, add_one_mul]
  rw [← subst_pow s, this, mul_inv_cancel₀ N', ← Nat.cast_one (R := ℂ_[p]), binomialSeries_nat, pow_one, subst_add s, subst_X s, ← coe_substAlgHom s, map_one, add_sub_cancel]
end ProPGrothendieck.CurvesOverTowers
