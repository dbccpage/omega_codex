import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.LastRowVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

instance cnt : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable

def FtC (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : ℝ) : Prop :=
  ∀ (D M : (Ad k)ˣ) (e y : Fin m → Ad k) (f : (Fin m → EE k) → ℂ), IsDif D →
      pinf M.val = 1 → (∀ i, pinf (e i) = 0) → Continuous f → HasCompactSupport f →
      ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
      c * Real.exp (m * ln M) * conj (psi (e ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x else 0

def evL (L : V →L[ℂ] AdelicBoundedContinuous k m) (g : G k m) : V →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ g).comp L
theorem evalComp_apply₂ (L : V →L[ℂ] AdelicBoundedContinuous k m) (g : G k m) (w : V) : evL L g w = L w g := rfl

def fg (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (g : G k m) : (Fin m → EE k) → ℂ := fun x => L (v x) g

theorem fg_cont (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (g : G k m) : Continuous (fg L v g) :=
  (evL L g).continuous.comp hv
theorem fg_supp (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hs : HasCompactSupport v) (g : G k m) :
    HasCompactSupport (fg L v g) := hs.comp_left (g := evL L g) (map_zero _)

def T (M : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (g : G k m) (ξ : Fin m → k) : ℂ :=
  ft (CutoffArchimedeanFunction M (fg L v g)) (g.inv *ᵥ ra ξ)

theorem T_eq (hb : AdeleComponentProperties k) {c : ℝ} (hc : FtC k m c) (D M : (Ad k)ˣ) (hD : IsDif D) (hM : pinf M.val = 1) (L : V →L[ℂ] AdelicBoundedContinuous k m)
    (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (g : G k m) (ξ : Fin m → k) :
    T M L v g ξ = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * (g.inv *ᵥ ra ξ) i) then
      c * Real.exp (m * ln M) * conj (psi (e' ⬝ᵥ (g.inv *ᵥ ra ξ))) * L (vh v (pinf ∘ (g.inv *ᵥ ra ξ))) g else 0 := by
  rw [T, ft_Fx_eq_ite_integral hb hc D M hD hM _ (fg_cont L v hv g) (fg_supp L v hs g)]
  congr 2
  exact integral_conj_ee_mul_eq_apply_vh v hv hs (evL L g) _

theorem inv_pow_le_prod_gauge (N : ℕ) (M' : (Ad k)ˣ) (y : Fin m → Ad k) (h : ∀ i, IsIntegralAdele₂ (M'.val * y i)) :
    ((1 + ‖pinf ∘ y‖) ^ (N * m))⁻¹ ≤ ∏ i, gz N M' (y i) := by
  have : ∀ i, gz N M' (y i) = ((1 + ‖pinf (y i)‖) ^ N)⁻¹ := fun i => by rw [gz, if_pos (h i)]
  simp only [this, Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
  calc ∏ i : Fin m, (1 + ‖pinf (y i)‖) ^ N ≤ ∏ _i : Fin m, (1 + ‖pinf ∘ y‖) ^ N :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
          pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_pi_norm (pinf ∘ y) i) 1) N
    _ = (1 + ‖pinf ∘ y‖) ^ (N * m) := by simp [pow_mul]

theorem T_le (hb : AdeleComponentProperties k) (hp : St_psi) {c : ℝ} (hc0 : 0 ≤ c) (hc : FtC k m c) (D M : (Ad k)ˣ) (hD : IsDif D) (hM : pinf M.val = 1)
    (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (N : ℕ) (C : ℝ)
    (hC : ∀ u, ‖vh v u‖ * (1 + ‖u‖) ^ (N * m) ≤ C) (g : G k m) (ξ : Fin m → k) :
    ‖T M L v g ξ‖ ≤ c * Real.exp (m * ln M) * ‖L‖ * C * ∏ i, gz N (M * D⁻¹) ((g.inv *ᵥ ra ξ) i) := by
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have P0 : 0 ≤ ∏ i, gz N (M * D⁻¹) ((g.inv *ᵥ ra ξ) i) := Finset.prod_nonneg fun i _ => decayWeight_nonneg₃ _ _ _
  rw [T_eq hb hc D M hD hM L v hv hs]
  split_ifs with h
  · set u := pinf ∘ (g.inv *ᵥ ra ξ) with hu
    have h1 : ‖L (vh v u) g‖ ≤ ‖L‖ * ‖vh v u‖ := ((L (vh v u)).norm_coe_le_norm g).trans (L.le_opNorm _)
    have a0 : 0 < (1 + ‖u‖) ^ (N * m) := by positivity
    have h2 : ‖vh v u‖ ≤ C * ((1 + ‖u‖) ^ (N * m))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ a0]; exact hC u
    have h3 := inv_pow_le_prod_gauge N (M * D⁻¹) _ h
    have h4 : ‖vh v u‖ ≤ C * ∏ i, gz N (M * D⁻¹) ((g.inv *ᵥ ra ξ) i) := h2.trans (mul_le_mul_of_nonneg_left h3 C0)
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc0, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc c * Real.exp (m * ln M) * ‖L (vh v u) g‖ ≤ c * Real.exp (m * ln M) * (‖L‖ * (C * ∏ i, gz N (M * D⁻¹) ((g.inv *ᵥ ra ξ) i))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))) (by positivity)
      _ = _ := by ring
  · rw [norm_zero]; positivity

theorem continuous_inv_mulVec_rationalVector (ξ : Fin m → k) : Continuous fun g : G k m => g.inv *ᵥ ra ξ :=
  Continuous.matrix_mulVec (Units.continuous_coe_inv (M := Matrix (Fin m) (Fin m) (Ad k))) continuous_const

theorem T_meas (hb : AdeleComponentProperties k) (hp : St_psi) {c : ℝ} (hc : FtC k m c) (D M : (Ad k)ˣ) (hD : IsDif D) (hM : pinf M.val = 1)
    (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (hvh : Continuous (vh v))
    (ξ : Fin m → k) : Measurable fun g => T M L v g ξ := by
  simp only [T_eq hb hc D M hD hM L v hv hs]
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {g : G k m | ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * (g.inv *ᵥ ra ξ) i)} =
        ⋂ i, (fun g : G k m => (M * D⁻¹).val * (g.inv *ᵥ ra ξ) i) ⁻¹' {x | IsIntegralAdele₂ x} := by ext g; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (hb.opn.2.preimage
      (continuous_const.mul ((continuous_apply i).comp (continuous_inv_mulVec_rationalVector ξ)))).measurableSet
  · refine Continuous.measurable ?_
    have h1 : Continuous fun g : G k m => e' ⬝ᵥ (g.inv *ᵥ ra ξ) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp (continuous_inv_mulVec_rationalVector ξ))
    have h2 : Continuous fun g : G k m => L (vh v (pinf ∘ (g.inv *ᵥ ra ξ))) g :=
      Continuous.eval (L.continuous.comp (hvh.comp ((continuous_infinitePart_comp hb).comp (continuous_inv_mulVec_rationalVector ξ)))) continuous_id
    exact (continuous_const.mul (continuous_conj.comp ((hp k).2.2.1.comp h1))).mul h2

def ThetaMajorantSum (N : ℕ) (M' : (Ad k)ˣ) (g : G k m) : ℝ≥0∞ := ∑' ξ : NonzeroVector k m, ENNReal.ofReal (∏ i, gz N M' ((g.inv *ᵥ ra ξ.1) i))

theorem measurable_gaugeSum (hb : AdeleComponentProperties k) (N : ℕ) (M' : (Ad k)ˣ) : Measurable (ThetaMajorantSum (m := m) N M') := by
  unfold ThetaMajorantSum
  refine Measurable.tsum fun ξ => ENNReal.measurable_ofReal.comp ?_
  exact Finset.measurable_prod _ fun i _ => (measurable_decayWeight hb N M').comp ((continuous_apply i).comp (continuous_inv_mulVec_rationalVector ξ.1)).measurable

def DualThetaSeries (M : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (g : G k m) : ℂ := ∑' ξ : NonzeroVector k m, T M L v g ξ.1

theorem Ps_le (M M' : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (N : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ g ξ, ‖T M L v g ξ‖ ≤ K * ∏ i, gz N M' ((g.inv *ᵥ ra ξ) i)) (g : G k m) :
    ‖DualThetaSeries M L v g‖ₑ ≤ ENNReal.ofReal K * ThetaMajorantSum N M' g := by
  unfold DualThetaSeries ThetaMajorantSum
  rw [← ENNReal.tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun ξ => ?_)
  rw [← ENNReal.ofReal_mul hK, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h g ξ.1)

theorem T_summable (M M' : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (N : ℕ) (K : ℝ)
    (h : ∀ g ξ, ‖T M L v g ξ‖ ≤ K * ∏ i, gz N M' ((g.inv *ᵥ ra ξ) i)) (g : G k m) (hg : ThetaMajorantSum N M' g ≠ ⊤) :
    Summable fun ξ : NonzeroVector k m => ‖T M L v g ξ.1‖ := by
  have := ENNReal.summable_toReal hg
  simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => decayWeight_nonneg₃ _ _ _)] at this
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => h g ξ.1) (this.mul_left K)

end GeneralLinearForms.Proofs₂.ContinuationEqualRank
