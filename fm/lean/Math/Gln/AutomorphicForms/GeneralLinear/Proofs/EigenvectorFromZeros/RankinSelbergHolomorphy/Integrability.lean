import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.UnramifiedValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem unif_ex (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
  exact ⟨Units.mk0 _ ne, h⟩

theorem q_pos (K : AdelicBasicFacts) (v : Pl k) : 0 < q v := lt_of_lt_of_le two_pos ((K.q1 k).1 v)

theorem logDet_diagonal_uniformiser (K : AdelicBasicFacts) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin n → ℤ) :
    lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k n) = -((∑ j, l j : ℤ) : ℝ) * Real.log (q v) := by
  have hn : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := (((K.bas k).nrm v ϖ.val).2.1 1).1 hϖ
  have hq := q_pos K v
  rw [logDet_localEmbed K.cmp K.ln]
  have : (dg fun j => ϖ ^ l j : GL (Fin n) (v.adicCompletion k)).val.det = ∏ j, ϖ.val ^ l j := by
    show (diagonal fun i => ((ϖ ^ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k)).det = _
    rw [det_diagonal]; simp
  rw [this, norm_prod, Real.log_prod (fun j _ => by rw [norm_zpow, hn]; positivity)]
  simp only [norm_zpow, hn, Real.log_zpow]
  push_cast
  rw [← Finset.sum_mul]
  ring

theorem exp_mul_log_eq_zpow_mul_exp (Q : ℝ) (hQ : 0 < Q) (d : ℝ) (hd : d = 1 / 2) (s : ℂ) (N : ℤ) (x : ℝ) :
    exp ((s - 1 / 2) * ((-(N : ℝ) * Real.log Q + x : ℝ) : ℂ)) = (((Q ^ d : ℝ) : ℂ) * (Q : ℂ) ^ (-s)) ^ N * exp ((s - 1 / 2) * x) := by
  have h0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [cpow_def_of_ne_zero h0, Real.rpow_def_of_pos hQ, ofReal_exp, ← ofReal_log hQ.le, ← Complex.exp_add, ← Complex.exp_int_mul,
    ← Complex.exp_add, hd]
  congr 1
  push_cast
  ring

theorem one_mem_boundedIntegralSet : (1 : G k n) ∈ (BoundedEntriesSet₂ ‖(1 : EE k)‖ : Set (G k n)) := by
  have h : ∀ a b : Fin n, (1 : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ box ‖(1 : EE k)‖ := by
    intro a b
    by_cases e : a = b
    · subst e
      rw [Matrix.one_apply_eq]
      exact ⟨by rw [map_one], fun v => by rw [map_one]; exact norm_one.le⟩
    · rw [Matrix.one_apply_ne e]
      exact ⟨by rw [map_zero, norm_zero]; exact norm_nonneg _, fun v => by rw [map_zero, norm_zero]; exact zero_le_one⟩
  exact fun a b => ⟨h a b, h a b⟩

theorem logDet_eq_zero_of_unipotent (K : AdelicBasicFacts) (y : G k n) (hy : Uni y) : lnd y = 0 := by
  unfold lnd
  rw [((K.mat (Ad k) n).z0 y).2.2.2.2.2.2 hy]
  have := (K.ln k).mul 1 1
  rw [mul_one] at this
  linarith

theorem unipotent_invariant_mul_whittakerCoeff [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (A : G k n → ℂ) (hA : IsUnipotentEquivariant₃ c A) (φ : G k n → ℂ) (hφ : Continuous φ) (hi : IsInvariantRationalUnipotentFromRow n φ) :
    IsInvariantUnipotentTrivialColumns 0 fun h => A h * co (-c) 0 φ h := by
  intro y h hy
  have hy1 : IsUnipotentTrivialColumns₂ (0 + 1) y := (((K.mat (Ad k) n).z0 y).2.2.1).1 hy.1
  show A (y * h) * co (-c) 0 φ (y * h) = _
  rw [hA y h hy.1, ((hC k _ (-c) φ _ hφ hi 0 (Nat.zero_le _)).2.2.1) y _ hy1]
  have e : psi (algebraMap k (Ad k) c * sup 0 y) * psi (algebraMap k (Ad k) (-c) * sup 0 y) = 1 := by
    rw [← (K.psi k).1, map_neg, neg_mul, add_neg_cancel]
    have := (K.psi k).2.2.2.1 0
    rwa [map_zero] at this
  linear_combination (A h * co (-c) 0 φ h) * e

theorem integrable_mul_whittakerCoeff_mul_exp_logDet [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (A : G k n → ℂ) (hA : Continuous A) (φ : AdelicBoundedContinuous k n) (hi : IsInvariantRationalUnipotentFromRow n φ) (s : ℂ)
    (hf : ∫⁻ h, (⨆ o ∈ (BoundedEntriesSet₂ ‖(1 : EE k)‖ : Set (G k n)), ‖A (h * o)‖ₑ) * ENNReal.ofReal (Real.exp ((s.re - 1 / 2) * lnd h)) ∂qm k n 0 < ⊤) :
    Continuous (fun h => A h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) ∧
    Integrable (fun h => A h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) (qm k n 0) := by
  have hW := (hC k _ (-c) φ _ φ.continuous hi 0 (Nat.zero_le _)).1
  have hc : Continuous (fun h => A h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h)) :=
    (hA.mul hW).mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logDet₃ K.ln))))
  refine ⟨hc, hc.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun h => ?_) (?_ : ∫⁻ h, ‖φ‖ₑ * ((⨆ o ∈ (BoundedEntriesSet₂ ‖(1 : EE k)‖ : Set (G k n)), ‖A (h * o)‖ₑ) *
    ENNReal.ofReal (Real.exp ((s.re - 1 / 2) * lnd h))) ∂qm k n 0 < ⊤)
  · have h1 : ‖A h‖ₑ ≤ ⨆ o ∈ (BoundedEntriesSet₂ ‖(1 : EE k)‖ : Set (G k n)), ‖A (h * o)‖ₑ := by
      refine le_trans ?_ (le_iSup₂ (f := fun o (_ : o ∈ (BoundedEntriesSet₂ ‖(1 : EE k)‖ : Set (G k n))) => ‖A (h * o)‖ₑ) 1 one_mem_boundedIntegralSet)
      rw [mul_one]
    have h2 : ‖co (-c) 0 φ h‖ₑ ≤ ‖φ‖ₑ := by
      rw [enorm_le_iff_norm_le]
      obtain ⟨L, hL1, hL⟩ := (K.co1 k n (-c)).clm 0
      rw [← hL φ]
      calc ‖L φ h‖ ≤ ‖L φ‖ := (L φ).norm_coe_le_norm h
        _ ≤ ‖L‖ * ‖φ‖ := L.le_opNorm φ
        _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)
        _ = _ := one_mul _
    have h3 : ‖exp ((s - 1 / 2) * lnd h)‖ₑ = ENNReal.ofReal (Real.exp ((s.re - 1 / 2) * lnd h)) := by
      rw [← ofReal_norm, Complex.norm_exp]
      congr 2
      simp
    rw [enorm_mul, enorm_mul, h3]
    calc ‖A h‖ₑ * ‖co (-c) 0 φ h‖ₑ * _ ≤ (⨆ o ∈ (BoundedEntriesSet₂ ‖(1 : EE k)‖ : Set (G k n)), ‖A (h * o)‖ₑ) * ‖φ‖ₑ * _ := by gcongr
      _ = _ := by ring
  · rw [lintegral_const_mul' _ _ enorm_ne_top]
    exact ENNReal.mul_lt_top enorm_lt_top hf

end GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
