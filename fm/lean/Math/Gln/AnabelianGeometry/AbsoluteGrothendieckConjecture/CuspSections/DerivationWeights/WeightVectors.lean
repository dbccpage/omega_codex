import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.Filtration
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}
variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

theorem pow_sub_pow_smul_mem_of_invariant (S : Submodule K (W0 R 3 → K)) (hS : ∀ x ∈ S, T x ∈ S) {v : W0 R 3 → K} {κ : K}
    (h : T v - κ • v ∈ S) (n : ℕ) : (T ^ n) v - κ ^ n • v ∈ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (T ^ (n + 1)) v - κ ^ (n + 1) • v =
        T ((T ^ n) v - κ ^ n • v) + κ ^ n • (T v - κ • v) := by
      rw [pow_succ', Module.End.mul_apply, map_sub, map_smul, pow_succ]
      module
    rw [e]
    exact S.add_mem (hS _ ih) (S.smul_mem _ h)

theorem aeval_sub_eval_smul_mem_of_invariant (S : Submodule K (W0 R 3 → K)) (hS : ∀ x ∈ S, T x ∈ S) {v : W0 R 3 → K} {κ : K}
    (h : T v - κ • v ∈ S) (g : K[X]) : aeval T g v - g.eval κ • v ∈ S := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    have e : aeval T (f + g) v - (f + g).eval κ • v =
        (aeval T f v - f.eval κ • v) + (aeval T g v - g.eval κ • v) := by
      rw [map_add, eval_add, LinearMap.add_apply]; module
    rw [e]; exact S.add_mem hf hg
  | monomial n a =>
    have e : aeval T (monomial n a) v - (monomial n a).eval κ • v = a • ((T ^ n) v - κ ^ n • v) := by
      rw [aeval_monomial, eval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      module
    rw [e]; exact S.smul_mem _ (pow_sub_pow_smul_mem_of_invariant S hS h n)

theorem aeval_apply_mem_of_invariant_series (S : Submodule K (W0 R 3 → K)) (hS : ∀ x ∈ S, T x ∈ S) {v : W0 R 3 → K}
    (h : v ∈ S) (g : K[X]) : aeval T g v ∈ S := by
  have h1 := aeval_sub_eval_smul_mem_of_invariant S hS (v := v) (κ := 0) (by simpa using hS v h) g
  have := S.add_mem h1 (S.smul_mem (g.eval 0) h)
  simpa using this

theorem aeval_apply_series_of_eigenvector {v : W0 R 3 → K} {κ : K} (h : T v = κ • v) (g : K[X]) :
    aeval T g v = g.eval κ • v := by
  have := aeval_sub_eval_smul_mem_of_invariant (T := T) ⊥ (by intro x hx; rw [Submodule.mem_bot] at hx; simp [hx])
    (v := v) (κ := κ) (by simp [h]) g
  rw [Submodule.mem_bot] at this
  exact sub_eq_zero.1 this

theorem aeval_X_sub_C_mul_apply_series (κ : K) (g : K[X]) (x : W0 R 3 → K) :
    aeval T ((X - C κ) * g) x = T (aeval T g x) - κ • aeval T g x := by
  simp [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply]

theorem aeval_mul_apply_series (f g : K[X]) (x : W0 R 3 → K) :
    aeval T (f * g) x = aeval T f (aeval T g x) := by
  rw [map_mul, Module.End.mul_apply]

theorem truncMul_weight_add_mem_lengthFiltration (hT : IsAugmentedDerivation T) {y z : W0 R 3 → K} {κ κ' : K} {d : ℕ}
    (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) (h1 : T y - κ • y ∈ lengthFiltration K R d)
    (h2 : T z - κ' • z ∈ lengthFiltration K R d) :
    T (truncMul y z) - (κ + κ') • truncMul y z ∈ lengthFiltration K R (d + 1) := by
  have e : T (truncMul y z) - (κ + κ') • truncMul y z =
      truncMul (T y - κ • y) z + truncMul y (T z - κ' • z) := by
    rw [hT.der, sub_truncMul, truncMul_sub, smul_truncMul, truncMul_smul]; module
  rw [e]
  refine Submodule.add_mem _ (lengthFiltration_mul h1 hz) ?_
  rw [add_comm d 1]; exact lengthFiltration_mul hy h2

theorem derivation_sq_sub_mem_lengthFiltration_two (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) {x : W0 R 3 → K}
    (hx : x ∈ lengthFiltration K R 1) : T (T x) - T x ∈ lengthFiltration K R 2 := by
  rw [mem_J2]
  refine ⟨by simp [seriesMatrixToLin_nil hT], fun i => ?_⟩
  rw [Pi.sub_apply, seriesMatrixToLin_w1 hT (seriesMatrixToLin_J1 hT x), seriesMatrixToLin_w1 hT hx, sub_eq_zero]
  simp only [seriesMatrixToLin_w1 hT hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← hPP, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
