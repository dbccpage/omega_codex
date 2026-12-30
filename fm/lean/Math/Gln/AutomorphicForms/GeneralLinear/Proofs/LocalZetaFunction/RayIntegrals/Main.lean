import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.RayIntegrals.ShellValues
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayIntegralEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem laurentMonomial_zero_neg_one (hq : 0 < q v) (n : ℕ) : qe v n 0 (-1) = ((√(q v) : ℂ) ^ (n + 1))⁻¹ := by
  have hs : 0 < √(q v) := Real.sqrt_pos.2 hq
  have e : -((0 : ℂ) - ((n : ℂ) + 1) / 2) * ((-1 : ℤ) : ℂ) * (Real.log (q v) : ℂ) = ((-(((n + 1 : ℕ) : ℝ) * Real.log √(q v)) : ℝ) : ℂ) := by
    rw [Real.log_sqrt hq.le]; push_cast; ring
  rw [qe, e, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs]
  push_cast; rfl

theorem act_map {H H' : Type} [Group H] [Group H'] (j : H →* H') (m : H →₀ ℂ) (Φ : H' → ℂ) (g : H') :
    act (m.mapDomain j) Φ g = m.sum fun z c => c * Φ (g * j z) := by
  unfold act
  exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

theorem arith {n : ℕ} (hn : 0 < n) (s : ℂ) (j : ℕ) : ((s ^ 2)⁻¹) ^ j * (s ^ (j * (n - 1)))⁻¹ = ((s ^ (n + 1))⁻¹) ^ j := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [inv_pow, inv_pow, ← mul_inv, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → St_chr → LevelIffLocalLevel → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 →
    GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → TruncatedOperatorFiniteSum → CongruenceIndicatorIsTestFunction → RayWhittakerCoefficient := by
  intro hb hp hm hco1 hcoC _ _ _ _ hc hq1 lcF _ _ _ hfs _ k _ _ _ _ v μ _ f α hRay
  obtain ⟨-, φ, hCl, hR, y, hy, hne⟩ := hRay
  have hCl' := hCl
  obtain ⟨hcf, -, M, hMd, hLev⟩ := hCl
  obtain ⟨φb, hφb⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.exists_boundedContinuous_of_class hCl'
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have Bs := hb k
  have hq2 : 2 ≤ q v := (hq1 k).1 v
  have hq : 0 < q v := by linarith
  have hnϖ : ‖ϖ.val‖ = (q v)⁻¹ := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ
  have hϖ1 : ‖ϖ.val‖ < 1 := by rw [hnϖ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  set t : v.adicCompletion k := pv v M.val * ϖ.val with htd
  have ht0 : t ≠ 0 := mul_ne_zero (M.isUnit.map (pv v)).ne_zero ϖ.ne_zero
  have htM : ‖t‖ ≤ ‖pv v M.val‖ := by rw [htd, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hϖ1.le
  have ht : ‖t‖ < 1 := by
    rw [htd, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hMd.2.1 v)) hϖ1
  have hL : HasLevelAlong v (finitePlaceEmbedding v) t φ := fun κ hκ g => by
    have h := GeneralLinearForms.Proofs₂.CutoffVectorConstruction.near_j hc M (κ := κ) ⟨hκ.1, fun a b => (hκ.2 a b).trans htM⟩
    exact hLev _ g ⟨h.1, fun w hw => absurd (Set.mem_univ w) hw, h.2.2⟩
  have hLW : HasLevelAlong v (finitePlaceEmbedding v) t (co 1 0 φ) := fun κ hκ g => GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance.coefficient_mul_right_of_invariant hco1 1 φ _ (fun g => hL κ hκ g) g
  have h2 : IsInvariantRationalUnipotentFromRow f.n φ := fun γ g _ => hcf.inv γ g
  have h0 : (⟨0, f.pos⟩ : Fin f.n).val = 0 := rfl
  have hV := measure_Om_ne_zero_and_ne_top Bs lcF μ (n := f.n) ht0 ht
  have hs2 : ((√(q v) : ℝ) : ℂ) ^ 2 = (q v : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  refine ⟨φ, hCl', RayDomainIndicator v f.n t, rayDomainIndicator_mem_testFunctions Bs lcF ht0 ht, y,
    co 1 0 φ y * (((1 - (q v)⁻¹) * (muM μ f.n f.n (RayDomain v f.n t)).toReal : ℝ) : ℂ), mul_ne_zero hne ?_, fun e he => ?_⟩
  · have h3 : 0 < 1 - (q v)⁻¹ := by rw [← hnϖ]; linarith
    exact_mod_cast (mul_pos h3 (ENNReal.toReal_pos hV.1 hV.2)).ne'
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le he
  obtain ⟨m, -, hm'⟩ := hfs k v f.n μ t j ht0 (RayDomainIndicator v f.n t) (rayDomainIndicator_mem_testFunctions Bs lcF ht0 ht)
  have e1 : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation j (RayDomainIndicator v f.n t)) φ = act (m.mapDomain (finitePlaceEmbedding v)) φb := by
    funext g; rw [hm' _ _ φ hL g, hφb, act_map]
  have e2 : (fun x => ex0 (fun z => co 1 0 φ (y * finitePlaceEmbedding v z)) x * restrictToDetValuation (j : ℤ) (RayDomainIndicator v f.n t) x) =
      (RayDomainShell v f.n t j).indicator fun _ => α ^ j * ((√(q v) : ℂ) ^ (j * (f.n - 1)))⁻¹ * co 1 0 φ y := by
    funext x
    by_cases hx : x ∈ RayDomainShell v f.n t j
    · rw [Set.indicator_of_mem hx, whittaker_value_on_shell hb hc hp hm hco1 hcoC hcf.cont h2 ht hL hy (hR y hy) h0 hq hx, restrictToDetValuation, if_pos hx.2, RayDomainIndicator,
        Set.indicator_of_mem hx.1, mul_one]
    · rw [Set.indicator_of_notMem hx, restrictToDetValuation]
      by_cases hv : Valued.v (of x).det = WithZero.exp (-(j : ℤ))
      · rw [if_pos hv, RayDomainIndicator, Set.indicator_of_notMem (fun h => hx ⟨h, hv⟩), mul_zero]
      · rw [if_neg hv, mul_zero]
  rw [e1, GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.co_act (hco1 k f.n 1) 0 _ φb, hφb, act_map, ← hm' _ (finitePlaceEmbedding v) (co 1 0 φ) hLW y]
  unfold LocalMatrixIntegral
  rw [e2, integral_indicator_const _ (Sh_meas Bs lcF hϖ t j), Measure.real, Sh_vol hb (by linarith) lcF μ hϖ ht0 ht h0 j, laurentMonomial_zero_neg_one hq,
    Complex.real_smul, zpow_natCast, mul_pow, ← arith f.pos, hs2]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.RayIntegralEvaluation
