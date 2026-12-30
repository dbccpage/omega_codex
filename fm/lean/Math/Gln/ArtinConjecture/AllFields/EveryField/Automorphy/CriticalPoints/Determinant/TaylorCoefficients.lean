import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
noncomputable section
open scoped Polynomial PowerSeries Nat
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalDeterminant
open ArtinSoluble ArtinSoluble.L An Filter Topology
variable {p : ℕ} [Fact p.Prime] {O C : Type} [CommRing O]

section
variable [CA.IsCNL O] [CommRing C] [Algebra O C]
variable (O) in
def eqv : Ser O Unit ≃ₐ[O] O⟦X⟧ := Ser.exists_equiv.choose
theorem eqv_X : eqv O (Ser.X O ()) = .X := Ser.exists_equiv.choose_spec ()
variable (C) in
def tay : Ser O Unit →+* C⟦X⟧ := (PowerSeries.map (algebraMap O C)).comp (eqv O).toRingHom
theorem tay_apply (r : Ser O Unit) : tay C r = (eqv O r).map (algebraMap O C) := rfl

theorem map_nil {R : Type} [CommRing R] [Algebra O R] [Algebra C R] [IsScalarTower O C R] (f : Ser O Unit →ₐ[O] R) {m : ℕ} (h : f (Ser.X O ()) ^ m = 0) (r) :
    f r = ∑ k ∈ .range m, (tay C r).coeff k • f (Ser.X O ()) ^ k := by
  have : Ser.X O () ^ m ∣ r - ∑ k ∈ .range m, (eqv O r).coeff k • Ser.X O () ^ k := by
    rw [← map_dvd_iff (eqv O), map_pow, eqv_X, PowerSeries.X_pow_dvd_iff]
    intro k l
    simp [eqv_X, PowerSeries.coeff_X_pow, l]
  simpa [h, sub_eq_zero, tay_apply] using map_dvd f this
end

variable [IsScal p O] [NormedField C] [Algebra O C]

theorem tay_injective [CharZero C] : Function.Injective (tay (O := O) C) := by
  refine (PowerSeries.map_injective _ ((RingHom.injective_iff_ker_eq_bot _).2 (by_contra fun h => ?_))).comp (eqv O).injective
  have := IsScal.p_mem (O := O)
  rw [← IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)] at this
  simp [NeZero.ne p] at this

theorem eq_of_le {a b : C} (h : ∀ e : ℕ, ‖a - b‖ ≤ 2 * (p : ℝ)⁻¹ ^ e) : a = b := by
  simpa [sub_eq_zero] using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Pow.inv_p_lt p)).const_mul 2) h

theorem coeff_exp (hp : 2 < p) {l : ℂ_[p]} (hl : ‖l‖ ≤ (p : ℝ)⁻¹) {Q : ℂ_[p][X]} {r : ℝ} (r0 : 0 < r)
    (h : ∀ w, ‖w‖ ≤ 1 → ‖NormedSpace.exp (w * l) - Q.eval w‖ ≤ r) (k) : ‖Q.coeff k - l ^ k / (k)!‖ ≤ r := by
  have t := tendstoUniformlyOn_tsum_nat (f := fun k (w : ℂ_[p]) => (w * l) ^ k / (k)!) (WeightCharacter.summable_sqrt p) (s := {w | ‖w‖ ≤ 1})
    fun k w m => WeightCharacter.norm_term' hp (WeightCharacter.mul_le m hl) k
  obtain ⟨M, a, b⟩ := ((Metric.tendstoUniformlyOn_iff.1 t r r0).and (eventually_gt_atTop k)).exists
  have := WeightCharacter.coeff_le (F := Q - ∑ i ∈ .range M, .monomial i (l ^ i / (i)!)) (r := r) (fun w m => ?_) k
  · simpa [Polynomial.coeff_monomial, b] using this
  have a := (a w m.le).le
  rw [(WeightCharacter.hasSum_exp hp (WeightCharacter.mul_le m.le hl)).tsum_eq] at a
  rw [Polynomial.eval_sub, ← dist_eq_norm]
  refine (dist_triangle_max _ (NormedSpace.exp (w * l)) _).trans (max_le ((dist_eq_norm' ..).trans_le (h w m.le)) (le_of_eq_of_le (congrArg _ ?_) a))
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_monomial]; ring

def lg (u : ℂ_[p]) : ℂ_[p] := P.padicLogarithm (u * (p : ℂ_[p]) ^ Int.log p ‖u‖)

theorem norm_padicLog_le_inv (hp : 2 < p) {u : ℂ_[p]} (h : IsInPowerDomain u) : ‖lg u‖ ≤ (p : ℝ)⁻¹ :=
  h.elim fun _ h => by rwa [lg, WeightCharacter.intLog_eq h, WeightCharacter.norm_log_of_pow hp h]

theorem exp_padicLog_pow_eq (hp : 2 < p) {u : ℂ_[p]} (h : IsInPowerDomain u) {d : ℤ} (e : ‖u‖ ^ 2 = (p : ℝ) ^ (-d)) :
    NormedSpace.exp (lg u) ^ (p ^ 2 - 1) = (u * (p : ℂ_[p]) ^ (-(d / 2))) ^ (p ^ 2 - 1) := by
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.le
  have := weightPow_intCast hp h (n := (p ^ 2 - 1 : ℕ)) (by rw [Nat.cast_pred (by positivity), Nat.cast_pow])
  rw [pw, ← lg, Int.cast_natCast, WeightCharacter.exp_nat hp (norm_padicLog_le_inv hp h), zpow_natCast] at this
  obtain ⟨k, h⟩ := h
  have n := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := (u * (p : ℂ_[p]) ^ k) ^ (p ^ 2 - 1)) (y := -1)
    (lt_max_of_lt_right (by rw [← sub_eq_add_neg, norm_neg, norm_one]; exact h.trans_lt (Pow.inv_p_lt p)))
  rw [norm_neg, norm_one, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) WeightCharacter.sq_ne, norm_mul, norm_zpow, WeightCharacter.norm_p, inv_zpow, mul_inv_eq_one₀ (by positivity)] at n
  rw [n, ← zpow_natCast, ← zpow_mul, zpow_right_inj₀ (by positivity) p1.ne'] at e
  rw [this, WeightCharacter.intLog_eq h, show k = -(d / 2) by omega]

variable [NormedAlgebra ℂ_[p] C]

variable (C) in
def ser (u : ℂ_[p]) : C⟦X⟧ := .mk fun k => algebraMap _ C (lg u) ^ k / (k)!

theorem taylor_power_eq_series (hp : 2 < p) (bd : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) {K : PField p} [FiniteDimensional ℚ_[p] K] [Algebra (NormalClosureIntegers K)[X] (Ser O Unit)]
    [PComplete p (Ser O Unit)] (j : NormalClosureIntegers K →+* O) (hj : ∀ a, algebraMap O C (j a) = algebraMap ℂ_[p] C (algebraMap _ _ a))
    (al : algebraMap (NormalClosureIntegers K)[X] (Ser O Unit) = Polynomial.eval₂RingHom ((algebraMap O _).comp j) (Ser.X O ())) {u : ℂ_[p]} (hu : IsInPowerDomain u)
    (nr : ∀ e, ∃ Q, Near K e (pw · u) Q) : tay C (atW K (Ser O Unit) (pw · u)) = ser C u := by
  ext k
  have co (Q : (NormalClosureIntegers K)[X]) : (tay C (algebraMap _ (Ser O Unit) Q)).coeff k = algebraMap _ C ((Q.map (algebraMap _ ℂ_[p])).coeff k) := by
    have : (tay C).comp (algebraMap (NormalClosureIntegers K)[X] (Ser O Unit)) = Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom ((algebraMap O C).comp j)) :=
      Polynomial.ringHom_ext (fun a => by simp [al, tay_apply]) (by simp [al, tay_apply, eqv_X])
    rw [← RingHom.comp_apply, this, Polynomial.coeff_map, ← hj]; simp
  refine eq_of_le (p := p) fun e => ?_
  obtain ⟨Q, h⟩ := nr e
  obtain ⟨c, d⟩ := WeightCharacter.pow_dvd_evalAtWeight_sub_of_near (R := Ser O Unit) nr h
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((tay C (algebraMap _ (Ser O Unit) Q)).coeff k) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub, ← map_sub, d, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ_[p], norm_smul, Nat.cast_pow, norm_pow, WeightCharacter.norm_p]
    exact mul_le_of_le_one_right (by positivity) (bd _)
  · rw [co, ser, PowerSeries.coeff_mk, ← map_pow, ← map_natCast (algebraMap ℂ_[p] C), ← map_div₀, ← map_sub, norm_algebraMap']
    exact coeff_exp hp (norm_padicLog_le_inv hp hu) (by positivity) (fun w m => by rw [Polynomial.eval_map_algebraMap]; exact h w m) k

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalDeterminant
