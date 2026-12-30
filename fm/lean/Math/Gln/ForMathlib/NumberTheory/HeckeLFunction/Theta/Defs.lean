import Gln.ForMathlib.Algebra.RealProducts
import Gln.ForMathlib.NumberTheory.HeckeCharacter.FinitePart
import Gln.ForMathlib.NumberTheory.HeckeCharacter.InfinityType
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.UnitLog

noncomputable section
namespace HeckeLFunction
open NumberField Complex AlgebraicNumberTheory HeckeCharacter
open scoped Classical ComplexConjugate Real

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def harmonicPoly (w : InfinitePlace K) (k : ℤ) (z : ℂ) : ℂ :=
  if w.IsReal then z ^ (k.natAbs % 2) else if 0 ≤ k then z ^ k.natAbs else conj z ^ k.natAbs

def gaussianKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (x : K) : ℂ :=
  ∏ w : InfinitePlace K, harmonicPoly w (k w) (w.embedding x * (Real.exp (u w) : ℝ)) *
    (Real.exp (-(π * w.mult * (w x) ^ 2 * Real.exp (2 * u w))) : ℝ)

def heckeTheta (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (J : Ideal (𝓞 K)) (u : InfinitePlace K → ℝ) : ℂ :=
  ∑' x : J, finitePart m T.eval ψ x * gaussianKernel T.k u ((x : 𝓞 K) : K)

def archTwist (T : InfinityType K) (u : InfinitePlace K → ℝ) : ℂ := cexp (-(I * (∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w * u w : ℝ)))

def thetaIntegrand (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (J : Ideal (𝓞 K)) (t : ℝ)
    (v : Fin (Units.rank K) → ℝ) : ℂ :=
  heckeTheta m T ψ J (fun w => unitLog K v w + t) * archTwist T (unitLog K v)

def thetaAverage (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (J : Ideal (𝓞 K)) (x : ℝ) : ℂ :=
  ∫ v in unitCube K, thetaIntegrand m T ψ J (Real.log x / Module.finrank ℚ K) v

def thetaSum (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (x : ℝ) : ℂ :=
  ∑ c, (ψ (rep c))⁻¹ * thetaAverage m T ψ (rep c) (x / (√(level m : ℝ) * Ideal.absNorm (rep c)))

def thetaConstantTerm (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) : ℂ :=
  ∑ c, (ψ (rep c))⁻¹ * (finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * ∫ v in unitCube K, archTwist T (unitLog K v))

theorem thetaAverage_eq (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (J : Ideal (𝓞 K)) (x : ℝ) :
    thetaAverage m T ψ J x = ∫ v in unitCube K, thetaIntegrand m T ψ J (Real.log x / Module.finrank ℚ K) v := rfl

theorem harmonicPoly_mul (w : InfinitePlace K) (k : ℤ) (y z : ℂ) : harmonicPoly w k (y * z) = harmonicPoly w k y * harmonicPoly w k z := by
  unfold harmonicPoly; split_ifs <;> simp [mul_pow]

theorem harmonicPoly_mul_of_norm_eq_one (w : InfinitePlace K) (k : ℤ) (p z : ℂ) (hp : ‖p‖ = 1) (hr : w.IsReal → conj p = p) :
    harmonicPoly w k (p * z) = p ^ k * harmonicPoly w k z := by
  have hc : conj p = p⁻¹ := (Complex.inv_eq_conj hp).symm
  simp only [harmonicPoly]
  split_ifs with h hk
  · rw [mul_pow]
    congr 1
    have hsq : p ^ (2 : ℤ) = 1 := by
      rw [zpow_two]
      nth_rw 1 [← hr h]
      rw [Complex.conj_mul', hp]; simp
    obtain ⟨j, hj⟩ : ∃ j : ℤ, k = (k.natAbs % 2 : ℕ) + 2 * j := ⟨(k - (k.natAbs % 2 : ℕ)) / 2, by omega⟩
    have hp0 : p ≠ 0 := fun e => by simp [e] at hp
    conv_rhs => rw [hj, zpow_add₀ hp0, zpow_natCast, zpow_mul, hsq, one_zpow, mul_one]
  · rw [mul_pow]
    congr 1
    conv_rhs => rw [← Int.natAbs_of_nonneg hk, zpow_natCast]
  · rw [map_mul, mul_pow, hc]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega

theorem norm_harmonicPoly (w : InfinitePlace K) (k : InfinitePlace K → ℤ) (z : ℂ) :
    ‖harmonicPoly w (k w) z‖ = ‖z‖ ^ (⟨k, 0⟩ : InfinityType K).degree w := by
  unfold harmonicPoly InfinityType.degree; split_ifs <;> simp

theorem harmonicPoly_phase_mul (w : InfinitePlace K) (k : ℤ) {a : K} (ha : a ≠ 0) (z : ℂ) :
    harmonicPoly w k (w.embedding a / (w a : ℝ) * z) = (w.embedding a / (w a : ℝ)) ^ k * harmonicPoly w k z :=
  harmonicPoly_mul_of_norm_eq_one w k _ z (norm_embedding_div_eq_one w ha) fun h => by
    rw [map_div₀, conj_ofReal, ← InfinitePlace.embedding_of_isReal_apply h, conj_ofReal]

theorem harmonicPoly_embedding_mul_ofReal (T : InfinityType K) (w : InfinitePlace K) (a : K) (ha : a ≠ 0) (r : ℝ) :
    harmonicPoly w (T.k w) (w.embedding a * (r : ℝ)) =
      (w.embedding a / (w a : ℝ)) ^ T.k w * ((w a * r : ℝ) : ℂ) ^ T.degree w := by
  have hne : ((w a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (InfinitePlace.pos_iff.2 ha).ne'
  rw [show w.embedding a * (r : ℝ) = w.embedding a / (w a : ℝ) * ((w a * r : ℝ) : ℂ) by push_cast; field_simp,
    harmonicPoly_phase_mul w _ ha, harmonicPoly, InfinityType.degree, conj_ofReal, ite_self, pow_ite]

theorem gaussianKernel_mul (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (γ x : K) (hγ : γ ≠ 0) :
    gaussianKernel k u (γ * x) = (⟨k, 0⟩ : InfinityType K).eval γ * gaussianKernel k (fun w => u w + Real.log (w γ)) x := by
  have hinf : (⟨k, 0⟩ : InfinityType K).eval γ = ∏ w : InfinitePlace K, (w.embedding γ / (w γ : ℝ)) ^ k w := by
    simp [InfinityType.eval]
  rw [hinf, gaussianKernel, gaussianKernel, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw : 0 < w γ := w.pos_iff.2 hγ
  have hwc : ((w γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have e1 : w.embedding (γ * x) * (Real.exp (u w) : ℝ) =
      w.embedding γ / (w γ : ℝ) * (w.embedding x * (Real.exp (u w + Real.log (w γ)) : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hw, map_mul]
    push_cast; field_simp
  have e2 : π * w.mult * w (γ * x) ^ 2 * Real.exp (2 * u w) =
      π * w.mult * w x ^ 2 * Real.exp (2 * (u w + Real.log (w γ))) := by
    rw [map_mul, mul_add, Real.exp_add, show 2 * Real.log (w γ) = Real.log (w γ) + Real.log (w γ) by ring,
      Real.exp_add, Real.exp_log hw]
    ring
  rw [e1, e2, harmonicPoly_phase_mul w (k w) hγ]
  ring

theorem norm_gaussianKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (x : K) :
    ‖gaussianKernel k u x‖ = ∏ w : InfinitePlace K, (w x * Real.exp (u w)) ^ (⟨k, 0⟩ : InfinityType K).degree w *
      Real.exp (-(π * w.mult * (w x) ^ 2 * Real.exp (2 * u w))) := by
  simp only [gaussianKernel, norm_prod, norm_mul, norm_harmonicPoly, InfinitePlace.norm_embedding_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_gaussianKernel_le (k : InfinitePlace K → ℤ) (a b : ℝ) (u : InfinitePlace K → ℝ)
    (h1 : ∀ w, a ≤ u w) (h2 : ∀ w, u w ≤ b) (x : K) :
    ‖gaussianKernel k u x‖ ≤ (∏ w : InfinitePlace K, Real.exp (b - a) ^ (⟨k, 0⟩ : InfinityType K).degree w) * ‖gaussianKernel k (fun _ => a) x‖ := by
  rw [norm_gaussianKernel, norm_gaussianKernel, ← Finset.prod_mul_distrib]
  refine AnalyticNumberTheory.prod_le_prod_of_nonneg (fun w _ => by positivity) fun w _ => ?_
  rw [← mul_assoc, ← mul_pow, show Real.exp (b - a) * (w x * Real.exp a) = w x * Real.exp b by
    rw [Real.exp_sub]; field_simp]
  gcongr
  · exact h2 w
  · exact h1 w

theorem continuous_gaussianKernel (k : InfinitePlace K → ℤ) (x : K) : Continuous fun u => gaussianKernel k u x := by
  unfold gaussianKernel harmonicPoly
  refine continuous_finsetProd _ fun w _ => ?_
  split_ifs <;> fun_prop

theorem gaussianKernel_apply_zero (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) : gaussianKernel k u (0 : K) = gaussianKernel k 0 0 := by
  simp [gaussianKernel]

theorem gaussianKernel_zero_zero (k : InfinitePlace K → ℤ) :
    gaussianKernel k 0 (0 : K) = ∏ w : InfinitePlace K, (0 : ℂ) ^ (⟨k, 0⟩ : InfinityType K).degree w := by
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold harmonicPoly InfinityType.degree
  split_ifs <;> simp

theorem archTwist_add (T : InfinityType K) (u v : InfinitePlace K → ℝ) :
    archTwist T (fun w => u w + v w) = archTwist T u * archTwist T v := by
  simp only [archTwist, ← Complex.exp_add, mul_add, Finset.sum_add_distrib]
  push_cast
  congr 1
  ring

theorem archTwist_const (T : InfinityType K) (hT : T.IsNormalized) (s : ℝ) : archTwist T (fun _ => s) = 1 := by
  simp only [archTwist, ← Finset.sum_mul]
  rw [show (∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w) = 0 from hT]
  simp

theorem archTwist_neg (T : InfinityType K) (u : InfinitePlace K → ℝ) : archTwist T.neg u = archTwist T (fun w => -u w) := by
  simp [archTwist, InfinityType.neg]

theorem conj_archTwist (T : InfinityType K) (u : InfinitePlace K → ℝ) : conj (archTwist T u) = archTwist T (fun w => -u w) := by
  simp [archTwist, ← Complex.exp_conj, Finset.sum_neg_distrib]

theorem archTwist_zero (T : InfinityType K) : archTwist T (fun _ => 0) = 1 := by simp [archTwist]

theorem eval_mul_archTwist_placeLog (T : InfinityType K) (a : K) : T.eval a * archTwist T (placeLog a) = (⟨T.k, 0⟩ : InfinityType K).eval a := by
  simp only [InfinityType.eval, Finset.prod_mul_distrib, Pi.zero_apply, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one, archTwist, placeLog, ← Complex.exp_sum, mul_assoc,
    ← Complex.exp_add]
  push_cast
  simp [Finset.mul_sum]

theorem continuous_archTwist (T : InfinityType K) : Continuous (archTwist T) := by
  unfold archTwist; fun_prop

theorem norm_archTwist (T : InfinityType K) (u : InfinitePlace K → ℝ) : ‖archTwist T u‖ = 1 := by
  rw [archTwist, Complex.norm_exp]; simp

theorem archTwist_logCoords (T : InfinityType K) (hT : T.IsNormalized) (p : (Fin (Units.rank K) → ℝ) × ℝ) :
    archTwist T (logCoords K p) = archTwist T (unitLog K p.1) :=
  (archTwist_add T _ fun _ => p.2 / Module.finrank ℚ K).trans (by rw [archTwist_const T hT, mul_one])

end HeckeLFunction
