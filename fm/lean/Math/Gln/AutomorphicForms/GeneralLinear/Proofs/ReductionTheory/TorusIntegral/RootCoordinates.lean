import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusIntegralRootProduct

theorem lint_pi {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] : ∀ (n : ℕ) (f : Fin n → E → ℝ≥0∞),
    (∀ i, Measurable (f i)) → ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have h1 := MeasurePreserving.lintegral_map_equiv (fun x : Fin (n + 1) → E => ∏ i, f i (x i)) _ e
    rw [h1]
    have h2 : ∀ a : E × (Fin n → E), ∏ i, f i (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm a) i) =
        f 0 a.1 * ∏ i : Fin n, f i.succ (a.2 i) := by
      intro a; rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [h2]
    have hm : Measurable (fun b : Fin n → E => ∏ i : Fin n, f i.succ (b i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    have h3 := lintegral_prod_mul (μ := μ) (ν := Measure.pi (fun _ : Fin n => μ)) (hf 0).aemeasurable hm.aemeasurable
    rw [show ∀ F : E × (Fin n → E) → ℝ≥0∞, ∫⁻ a, F a ∂(μ.prod (Measure.pi fun j : Fin n => (fun _ : Fin (n + 1) => μ) ((0 : Fin (n + 1)).succAbove j))) = ∫⁻ a, F a ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) from fun _ => rfl, h3, lint_pi μ n _ (fun i => hf _), Fin.prod_univ_succ]

variable {H : Type} [CommGroup H] {n : ℕ}
def T (t : Fin n → H) (m : ℕ) : H := if h : m < n then t ⟨m, h⟩ else 1
def P (b : Fin n → H) (m : ℕ) : H := ∏ j : Fin n with m ≤ j.val, b j
def rt' (t : Fin n → H) (i : Fin n) : H := t i * (T t (i.val + 1))⁻¹

theorem P_step (b : Fin n → H) (i : Fin n) : P b i.val = b i * P b (i.val + 1) := by
  unfold P
  have : (Finset.univ.filter fun j : Fin n => i.val ≤ j.val) =
      insert i (Finset.univ.filter fun j : Fin n => i.val + 1 ≤ j.val) := by
    ext j; simp [Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp)]
theorem P_top (b : Fin n → H) (m : ℕ) (h : n ≤ m) : P b m = 1 := by
  unfold P; apply Finset.prod_eq_one; intro j hj; simp at hj; omega
theorem prod_rootCoordinate_eq (t : Fin n → H) : ∀ d m, m + d = n → P (rt' t) m = T t m
  | 0, m, h => by rw [P_top _ _ (by omega)]; simp [T]; omega
  | d + 1, m, h => by
    have hm : m < n := by omega
    have := P_step (rt' t) ⟨m, hm⟩
    simp only at this
    rw [this, prod_rootCoordinate_eq t d (m + 1) (by omega)]; simp only [rt', inv_mul_cancel_right]; simp [T, hm]
theorem T_P (b : Fin n → H) (m : ℕ) : T (fun i : Fin n => P b i.val) m = P b m := by
  unfold T; split
  · rfl
  · rw [P_top _ _ (by omega)]
theorem T_mul (s t : Fin n → H) (m : ℕ) : T (s * t) m = T s m * T t m := by
  unfold T; split <;> simp

def eqv [TopologicalSpace H] [IsTopologicalGroup H] : (Fin n → H) ≃ₜ* (Fin n → H) where
  toFun := rt'
  invFun b i := P b i.val
  left_inv t := by
    ext i; simp only; rw [prod_rootCoordinate_eq t (n - i.val) i.val (by omega)]; simp [T]
  right_inv b := by
    ext i; simp only [rt']; rw [T_P, P_step]; simp
  map_mul' s t := by
    ext i; simp only [rt', T_mul, Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := by
    refine continuous_pi fun i => (continuous_apply i).mul (Continuous.inv ?_)
    unfold T; split
    · exact continuous_apply _
    · exact continuous_const
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    unfold P; exact continuous_finsetProd _ fun j _ => continuous_apply j

theorem core [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] (f : Fin n → H → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hfin : ∀ i, ∫⁻ x, f i x ∂μ < ⊤) :
    ∫⁻ t, ∏ i, f i (rt' t i) ∂Measure.pi (fun _ : Fin n => μ) < ⊤ := by
  set ν := Measure.pi (fun _ : Fin n => μ) with hν
  have hm : Measurable (fun b : Fin n → H => ∏ i, f i (b i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have h1 : ∫⁻ t, ∏ i, f i (rt' t i) ∂ν = ∫⁻ b, ∏ i, f i (b i) ∂(ν.map (eqv (H := H) (n := n))) :=
    (lintegral_map hm (eqv (H := H) (n := n)).continuous.measurable).symm
  rw [h1, Measure.isMulLeftInvariant_eq_smul (ν.map (eqv (H := H) (n := n))) ν, lintegral_smul_measure, show ∫⁻ a, ∏ i, f i (a i) ∂ν = _ from lint_pi μ n f hf]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.prod_lt_top fun i _ => hfin i)

end GeneralLinearForms.Proofs₂.TorusIntegralRootProduct
