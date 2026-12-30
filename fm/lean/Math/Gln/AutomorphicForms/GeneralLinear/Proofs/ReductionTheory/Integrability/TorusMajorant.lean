import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def X (N : ℕ) (M : (Ad k)ˣ) (σ : ℝ) (t : Fin n → (Ad k)ˣ) : ℝ :=
  (∏ i, gz N M (rt t i).val) * Real.exp (σ * ∑ i, ln (t i))

theorem X_nonneg (N : ℕ) (M : (Ad k)ˣ) (σ : ℝ) (t : Fin n → (Ad k)ˣ) : 0 ≤ X N M σ t :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le

theorem X_meas [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (N : ℕ) (M : (Ad k)ˣ) (σ : ℝ) :
    Measurable (X N M σ : (Fin n → (Ad k)ˣ) → ℝ) := by
  unfold X
  refine Measurable.mul (Finset.measurable_prod _ fun i _ => (measurable_decayWeight hb N M).comp (measurable_rt_val i)) ?_
  exact Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_ln_apply hl i))

theorem key (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (ho : OmApi k n) (N : ℕ) (M : (Ad k)ˣ) (σ b b' C : ℝ) (hσ : 0 ≤ σ)
    (hb : ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k n)), |lnd o| ≤ b) (hb' : ∀ o ∈ (BoundedEntriesSet₂ 2 : Set (G k n)), |lnd o| ≤ b')
    (g y o : G k n) (γ : GL (Fin n) k) (t c : Fin n → (Ad k)ˣ) (hy : Uni y) (hO : o ∈ BoundedEntriesSet₂ C)
    (e : rat γ * g = y * dg t * o) (hc : (dg c : G k n) ∈ BoundedEntriesSet₂ 2) :
    (∏ i, gz N M (rt t i).val) * Real.exp (σ * lnd g) ≤ ((∏ _i : Fin n, (4 : ℝ) ^ N) * Real.exp (σ * (b + b'))) * X N M σ (t * c) := by
  have h1 : lnd g = ∑ i, ln (t i) + lnd o := by
    have := congrArg lnd e
    rw [ho.lnd.2.1, ho.lnd.2.2, ho.lnd.2.1, ho.lnd.2.1, logNormDet_eq_zero_of_unipotent₂ hl hm y hy, logNormDet_diagonal_eq_sum hl hm] at this
    linarith
  have h2 : ∑ i, ln ((t * c) i) = ∑ i, ln (t i) + lnd (dg c : G k n) := by
    rw [logNormDet_diagonal_eq_sum hl hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hl.mul _ _
  have h3 : σ * lnd g ≤ σ * (b + b') + σ * ∑ i, ln ((t * c) i) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hσ
    have := abs_le.1 (hb o hO)
    have := abs_le.1 (hb' _ hc)
    rw [h1, h2]; linarith
  have h4 : ∏ i, gz N M (rt t i).val ≤ (∏ _i : Fin n, (4 : ℝ) ^ N) * ∏ i, gz N M (rt (t * c) i).val := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => decayWeight_nonneg₃ _ _ _) fun i _ => ?_
    rw [rootCoordinate_mul, Units.val_mul]
    exact decayWeight_le_mul_of_integral N M _ _ (rootCoordinate_integral_and_norm_le hc i).1 (rootCoordinate_integral_and_norm_le hc i).2
  unfold X
  calc _ ≤ ((∏ _i : Fin n, (4 : ℝ) ^ N) * ∏ i, gz N M (rt (t * c) i).val) *
        Real.exp (σ * (b + b') + σ * ∑ i, ln ((t * c) i)) :=
        mul_le_mul h4 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le
          (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _))
    _ = _ := by rw [Real.exp_add]; ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → St_mat → ReductionTheoryDef3 → St_red → St_tor0 → ReductionTheoryDef2 → St_int0 := by
  intro hb hl hm ho hr ht hj k _ _ _ n σ hσ
  have hσ0 : 0 ≤ σ := (Nat.cast_nonneg n).trans hσ.le
  obtain ⟨N, hN⟩ := ht k n σ hσ
  refine ⟨N, fun M => ?_⟩
  obtain ⟨B0, hB0, hmaj⟩ := hj k n 0 (cR k n)
  obtain ⟨b, -, hbd⟩ := logNormDet_bounded_on_boundedSet (ho k n) (cR k n)
  obtain ⟨b', -, hbd'⟩ := logNormDet_bounded_on_boundedSet (ho k n) 2
  set c0 : ℝ := (∏ _i : Fin n, (4 : ℝ) ^ N) * Real.exp (σ * (b + b')) with hc0
  have hc0p : 0 ≤ c0 := by positivity
  set I : ℝ≥0∞ := ∫⁻ t : Fin n → (Ad k)ˣ, ENNReal.ofReal ((∏ i, gz N M (rt t i).val) *
    Real.exp (∑ i, (σ - ((n : ℝ) - 1 - 2 * i.val)) * ln (t i))) ∂(Measure.pi fun _ => Measure.haar) with hI
  have hIf : I < ⊤ := hN M
  have hfin : B0 * ENNReal.ofReal c0 * I ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hB0.ne ENNReal.ofReal_ne_top) hIf.ne
  refine ⟨(B0 * ENNReal.ofReal c0 * I).toReal, ENNReal.toReal_nonneg, fun K A hA hinv => ?_⟩
  have hM := hmaj (fun g => ‖A g‖ₑ * ENNReal.ofReal (Real.exp (σ * lnd g)))
    (fun t => ENNReal.ofReal K * ENNReal.ofReal (c0 * X N M σ t))
    (measurable_const.mul (measurable_const.mul (X_meas (hb k) (hl k) N M σ)).ennreal_ofReal) ?_
  · refine hM.trans (le_of_eq ?_)
    have e1 : ∀ t : Fin n → (Ad k)ˣ, ENNReal.ofReal K * ENNReal.ofReal (c0 * X N M σ t) *
        ENNReal.ofReal (Real.exp (-∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) =
        (ENNReal.ofReal K * ENNReal.ofReal c0) * ENNReal.ofReal ((∏ i, gz N M (rt t i).val) *
          Real.exp (∑ i, (σ - ((n : ℝ) - 1 - 2 * i.val)) * ln (t i))) := by
      intro t
      rw [ENNReal.ofReal_mul hc0p, mul_assoc, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (X_nonneg _ _ _ _)]
      congr 3
      unfold X
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ← hI,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    ring
  · intro g
    obtain ⟨γ, y, t, o, hγ, hy, hO, e, -⟩ := (hr k n).2 0 g
    refine ⟨γ, y, o, t, hγ, hy, hO, e, fun c hc => ?_⟩
    have h1 : ‖A g‖ ≤ K * ∏ i, gz N M (rt t i).val := by
      have h := hA y t o hy hO
      have hi : ‖A (rat γ * g)‖ = ‖A g‖ := hinv γ g hγ
      rw [← e, hi] at h
      have hf : (Finset.univ.filter fun i : Fin n => 0 ≤ i.val ∧ i.val < n) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => ⟨Nat.zero_le _, i.2⟩
      rwa [hf] at h
    have hP : 0 ≤ ∏ i, gz N M (rt t i).val := Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _
    calc ‖A g‖ₑ * ENNReal.ofReal (Real.exp (σ * lnd g))
        ≤ (ENNReal.ofReal K * ENNReal.ofReal (∏ i, gz N M (rt t i).val)) * ENNReal.ofReal (Real.exp (σ * lnd g)) := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_mul' hP]
          exact ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal K * ENNReal.ofReal ((∏ i, gz N M (rt t i).val) * Real.exp (σ * lnd g)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hP]
      _ ≤ _ := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          exact key (hl k) (hm _ n) (ho k n) N M σ b b' (cR k n) hσ0 hbd hbd' g y o γ t c hy hO e hc

end GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant
