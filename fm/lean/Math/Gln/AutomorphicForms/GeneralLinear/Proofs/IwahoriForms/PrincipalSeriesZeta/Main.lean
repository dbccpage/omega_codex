import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.ConvergenceRegion
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem prod_list {n : ℕ} (α : List ℂ) (hlen : α.length = n) (g : ℂ → ℂ) : ∏ i : Fin n, g (α.getD i.val 1) = (α.map g).prod := by
  subst hlen
  rw [← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.2]

theorem getD_ne (α : List ℂ) (hα : (0 : ℂ) ∉ α) (i : ℕ) : α.getD i 1 ≠ 0 := by
  by_cases h : i < α.length
  · rw [List.getD_eq_getElem _ _ h]; exact fun e => hα (e ▸ List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; exact one_ne_zero

theorem prod_a {n : ℕ} (α : List ℂ) (hlen : α.length = n) (c₀ X Q : ℂ) (d : ℤ) :
    ∏ i : Fin n, (c₀ * (α.getD i.val 1 * X) ^ d * (1 - (Q * α.getD i.val 1 * X)⁻¹) / (1 - α.getD i.val 1 * X)) =
      c₀ ^ n * (∏ i : Fin n, α.getD i.val 1) ^ d * X ^ (d * n) * (α.map fun z => (1 - (Q * z * X)⁻¹) / (1 - z * X)).prod := by
  rw [← prod_list α hlen fun z => (1 - (Q * z * X)⁻¹) / (1 - z * X)]
  have : ∀ i : Fin n, c₀ * (α.getD i.val 1 * X) ^ d * (1 - (Q * α.getD i.val 1 * X)⁻¹) / (1 - α.getD i.val 1 * X) =
      c₀ * α.getD i.val 1 ^ d * X ^ d * ((1 - (Q * α.getD i.val 1 * X)⁻¹) / (1 - α.getD i.val 1 * X)) := fun i => by
    rw [mul_zpow]; ring
  simp only [this]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_zpow,
    _root_.zpow_mul, zpow_natCast]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → GodementJacquet.St_nu → LocalZetaFunction.St_chr → St_g1 → LevelFunctionExtensionMeasurable → St_pS → MatrixIntegrationIwasawa → CharacterIntegralOverBall → TateIntegralOverLargeBall → UnramifiedPrincipalSeriesZeta := by
  intro hq _ _ hbas hcmp hpsi _ _ hmat _ _ _ _ _ _ hlcF hlcF2 _ _ _ _ _ hnu hchr hg1 hexm hpS hpM hpO hpD k _ _ v μ _ n α f t hlen hα t0 t1 hInd hLj
  have Bs := hbas k
  have C := hcmp k n
  have hm := hmat (v.adicCompletion k) n
  haveI : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  have L := hlcF2 k v μ inferInstance
  have q1 : 1 < q v := by have := (hq k).1 v; linarith
  obtain ⟨ν, hν⟩ := hnu (v.adicCompletion k) n (KO v n) (L.cpt n).1
  obtain ⟨ρ, hχ⟩ := hchr k v
  set χ : v.adicCompletion k → ℂ := fun x => psi (ev v x) with hχd
  have h1 : ∀ x, ‖χ x‖ = 1 := fun x => (hpsi k).2.1 _
  have hχc : Continuous χ := (hpsi k).2.2.1.comp (Bs.cont.2.2 v).2
  obtain ⟨fc, fm⟩ := hexm k v n t f t0 hLj
  obtain ⟨B, hB⟩ := (L.cpt n).1.exists_bound_of_continuousOn fc.continuousOn
  have hdet : ∀ κ ∈ KO v n, ‖κ.val.det‖ = 1 := fun κ hκ => ((L.cpt n).2 κ hκ).2.1
  obtain ⟨c, c0, hM⟩ := hpM k v n μ ν hν
  obtain ⟨d, c₀, R₀, c₀p, hD⟩ := hpD k v μ χ ρ hχ
  obtain ⟨R1, hR1⟩ := sr_small (n := n) hχ t0 t1
  obtain ⟨σ, hσ⟩ := exists_norm_mul_qs_lt_one q1 α
  filter_upwards [eventually_ge_atTop (max (max R₀ R1) 1)] with R hR
  have hRa : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRb : R1 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hRc : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  have V0 : ((μ.real (Metric.closedBall (0 : v.adicCompletion k) R) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (Metric.measure_closedBall_pos μ _ hRc).ne' measure_closedBall_lt_top.ne).ne'
  have S0 := sr_pos hχ hχc hν hRc.le
  refine ⟨(c : ℂ)⁻¹ * (c₀ ^ n * (∏ i : Fin n, α.getD i.val 1) ^ d) * (∏ p : Tri n, (if p.1.1 = p.1.2 then 1 else ((μ.real (Metric.closedBall (0 : v.adicCompletion k) R) : ℝ) : ℂ))) *
    ∫ κ, (SR χ R n).indicator (fun _ => (1 : ℂ)) κ ∂ν, d * n, σ, ?_, fun s hs => ?_⟩
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast c0.ne')) (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast c₀p.ne')) (zpow_ne_zero _ ?_))) ?_) S0
    · exact Finset.prod_ne_zero_iff.2 fun i _ => getD_ne α hα _
    · exact Finset.prod_ne_zero_iff.2 fun p _ => by split_ifs; exacts [one_ne_zero, V0]
  · have D : Dat μ χ α R s (fun i => c₀ * (α.getD i 1 * qs v s) ^ d * (1 - (q v * α.getD i 1 * qs v s)⁻¹) / (1 - α.getD i 1 * qs v s)) ((μ.real (Metric.closedBall (0 : v.adicCompletion k) R) : ℝ) : ℂ) :=
      ⟨fun i u => (hD _ s R u (getD_ne α hα i) (hσ s hs i) hRa).1, fun i u hu => (hD _ s R u (getD_ne α hα i) (hσ s hs i) hRa).2 hu,
        fun u => (hpO k v μ χ ρ R u hχ).1, fun u => (hpO k v μ χ ρ R u hχ).2⟩
    have hi := joint Bs C hχ h1 hχc.measurable hInd fm hν hdet hB hRc.le D
    obtain ⟨hint, hval⟩ := hM (PrincipalSeriesZetaIntegrand χ f R s) (meas_Hs hχc.measurable fm R s) hi
    have hv := joint_val Bs C hχ hInd hν hdet hRc.le D hi (fun κ hκ hS => sr_fix Bs C hm hg1 hInd t1 hLj hκ (hR1 R hRb κ hS))
    have hsum := hpS k v n μ f (TruncatedTraceCharacter₂ v n R) s hint
    have e : ∫ x, PrincipalSeriesZetaIntegrand χ f R s x ∂muM μ n n = (c : ℂ)⁻¹ * ∫ x, GG χ f R s x ∂((Measure.pi fun _ => μ).prod ν) := by
      have : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
      rw [eq_inv_mul_iff_mul_eq₀ this]; exact hval
    convert hsum using 1
    refine Eq.trans ?_ e.symm
    rw [hv, prod_a α hlen]
    ring

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
