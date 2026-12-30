import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

def binomialSeriesEval (ι : ℤ_[p] →+* R) (T : R) (a : ℤ_[p]) : R :=
  ∑' k : ℕ, ι (Ring.choose a k) * T ^ k

theorem norm_ringChoose_mul_pow_le (ι : ℤ_[p] →+* R) (hι : ∀ x, ‖ι x‖ ≤ 1) (T : R) (a : ℤ_[p]) (k : ℕ) :
    ‖ι (Ring.choose a k) * T ^ k‖ ≤ ‖T‖ ^ k :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hι _)).trans (norm_pow_le _ _))

theorem summable_ringChoose_mul_pow (ι : ℤ_[p] →+* R) (hι : ∀ x, ‖ι x‖ ≤ 1) {T : R} (hT : ‖T‖ < 1)
    (a : ℤ_[p]) : Summable (fun k : ℕ => ι (Ring.choose a k) * T ^ k) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hT)
    (norm_ringChoose_mul_pow_le ι hι T a)

theorem binomialSeriesEval_nat (ι : ℤ_[p] →+* R) (T : R) (n : ℕ) :
    binomialSeriesEval ι T (n : ℤ_[p]) = (1 + T) ^ n := by
  unfold binomialSeriesEval
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero,
      zero_mul])]
  rw [add_comm (1 : R) T, (Commute.one_right T).add_pow]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Ring.choose_natCast, map_natCast, one_pow, mul_one, (Nat.cast_commute _ _).eq]

theorem binomialSeriesEval_cont (ι : ℤ_[p] →+* R) (hι : ∀ x, ‖ι x‖ ≤ 1) (hιc : Continuous ι) {T : R}
    (hT : ‖T‖ < 1) : Continuous (binomialSeriesEval ι T) := by
  unfold binomialSeriesEval
  refine continuous_tsum (fun k => ?_) (summable_geometric_of_lt_one (norm_nonneg _) hT)
    (fun k a => norm_ringChoose_mul_pow_le ι hι T a k)
  exact (hιc.comp (PadicInt.continuous_choose k)).mul continuous_const

theorem binomialSeriesEval_add (ι : ℤ_[p] →+* R) (hι : ∀ x, ‖ι x‖ ≤ 1) (hιc : Continuous ι) {T : R}
    (hT : ‖T‖ < 1) (a b : ℤ_[p]) :
    binomialSeriesEval ι T (a + b) = binomialSeriesEval ι T a * binomialSeriesEval ι T b := by
  have hc := binomialSeriesEval_cont ι hι hιc hT
  have hd : DenseRange (Prod.map (Nat.cast : ℕ → ℤ_[p]) (Nat.cast : ℕ → ℤ_[p])) :=
    PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast
  have h := hd.equalizer (g := fun x : ℤ_[p] × ℤ_[p] => binomialSeriesEval ι T (x.1 + x.2))
    (h := fun x : ℤ_[p] × ℤ_[p] => binomialSeriesEval ι T x.1 * binomialSeriesEval ι T x.2)
    (hc.comp (continuous_fst.add continuous_snd))
    ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
    (by
      funext x
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
      rw [← Nat.cast_add, binomialSeriesEval_nat, binomialSeriesEval_nat, binomialSeriesEval_nat, pow_add])
  exact congrFun h (a, b)

theorem binomialSeriesEval_sub_one (ι : ℤ_[p] →+* R) (hι : ∀ x, ‖ι x‖ ≤ 1) {T : R} (hT : ‖T‖ < 1)
    (a : ℤ_[p]) :
    binomialSeriesEval ι T a - 1 = ∑' k : ℕ, ι (Ring.choose a (k + 1)) * T ^ (k + 1) := by
  unfold binomialSeriesEval
  rw [(summable_ringChoose_mul_pow ι hι hT a).tsum_eq_zero_add, Ring.choose_zero_right, map_one, pow_zero,
    one_mul, add_sub_cancel_left]

theorem binomialSeriesEval_norm (ι : ℤ_[p] →+* R) (hι : ∀ x, ‖ι x‖ ≤ 1) {T : R} (hT : ‖T‖ < 1)
    (a : ℤ_[p]) : ‖binomialSeriesEval ι T a - 1‖ ≤ ‖T‖ := by
  rw [binomialSeriesEval_sub_one ι hι hT]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun k => ?_)
  refine (norm_ringChoose_mul_pow_le ι hι T a (k + 1)).trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hT.le)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
