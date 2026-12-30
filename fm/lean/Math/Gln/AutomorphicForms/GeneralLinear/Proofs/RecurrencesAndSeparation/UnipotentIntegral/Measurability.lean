import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.UnipotentIntegral.TestFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis

variable {K : Type} [NormedField K] {n : ℕ}

def fac (s : ℂ) (d : Fin n → K) : ℂ := ∏ i : Fin n, exp ((s - (n + 1) / 2 + i.val) * Real.log ‖d i‖)

theorem fac_bd (s : ℂ) (hs : ((n : ℝ) + 1) / 2 ≤ s.re) {R : ℝ} (R1 : 1 ≤ R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ d : Fin n → K, ‖d‖ ≤ R → ‖fac s d‖ ≤ M := by
  refine ⟨∏ i : Fin n, Real.exp ((s.re - ((n : ℝ) + 1) / 2 + i.val) * Real.log R), Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le, fun d hd => ?_⟩
  unfold fac
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  have e : (s - ((n : ℂ) + 1) / 2 + (i.val : ℂ)).re = s.re - ((n : ℝ) + 1) / 2 + i.val := by
    have : (((n : ℂ) + 1) / 2) = (((n : ℝ) + 1) / 2 : ℝ) := by push_cast; rfl
    rw [this]; simp
  rw [e]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _; linarith))
  rcases (norm_nonneg (d i)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact Real.log_nonneg R1
  · exact Real.log_le_log h ((norm_le_pi_norm d i).trans hd)

theorem norm_extendByZero_le₃ {L : GL (Fin n) K → ℂ} {C : ℝ} (hC : ∀ g, ‖L g‖ ≤ C) (x : Mx n K) : ‖ex0 L x‖ ≤ C := by
  unfold ex0
  split_ifs
  · exact hC _
  · rw [norm_zero]; exact (norm_nonneg _).trans (hC 1)

theorem glue_diagonalIndex (p : (Fin n → K) × (Off n → K)) (i : Fin n) : glue p (dgT i) = p.1 i :=
  congrFun (congrArg Prod.fst (split_glue p)) i

theorem extendByZero_triangular_glue {L : GL (Fin n) K → ℂ} {χ : K → ℂ} (hW : ∀ y g, Uni y → L (y * g) = χ (sup 0 y) * L g) (p : (Fin n → K) × (Off n → K))
    (h : ∀ i, p.1 i ≠ 0) : ex0 L (of.symm (tri (glue p))) = χ (∑ j, p.2 j * xi p.1 j) * L (dg fun i => Units.mk0 (p.1 i) (h i)) := by
  have h' : ∀ i, glue p (dgT i) ≠ 0 := fun i => by rw [glue_diagonalIndex]; exact h i
  obtain ⟨y, hy, e1, e2⟩ := tri_fac (glue p) h'
  rw [extendByZero_triangular L _ h', e1, hW y _ hy, e2, split_glue]
  congr 2
  exact congrArg dg (funext fun i => Units.ext (glue_diagonalIndex p i))

variable [MeasurableSpace K]

def splitE : (Tri n → K) ≃ᵐ (Fin n → K) × (Off n → K) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Tri n => K) eS).symm.trans (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Off n => K)

theorem splitE_ap (b : Tri n → K) : splitE b = split b := rfl

theorem split_mp (μ : Measure K) [SigmaFinite μ] :
    MeasurePreserving (splitE (K := K) (n := n)) (Measure.pi fun _ => μ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Off n => μ)).comp ((measurePreserving_piCongrLeft (fun _ : Tri n => μ) eS).symm _)

theorem tri_meas : Measurable fun b : Tri n → K => (of.symm (tri b) : Mx n K) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun c => ?_
  by_cases h : a ≤ c
  · have : (fun b : Tri n → K => (of.symm (tri b) : Mx n K) a c) = fun b => b ⟨(a, c), h⟩ := funext fun b => dif_pos h
    rw [this]; exact measurable_pi_apply _
  · have : (fun b : Tri n → K => (of.symm (tri b) : Mx n K) a c) = fun _ => 0 := funext fun b => dif_neg h
    rw [this]; exact measurable_const

theorem fac_meas [BorelSpace K] (s : ℂ) : Measurable (fac (K := K) (n := n) s) := by
  unfold fac
  refine Finset.measurable_prod _ fun i _ => ?_
  fun_prop

end GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
