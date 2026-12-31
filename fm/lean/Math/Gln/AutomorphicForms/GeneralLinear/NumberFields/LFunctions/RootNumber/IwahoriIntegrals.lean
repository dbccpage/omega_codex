import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.RationalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
namespace Loc
open GeneralLinearForms.IwahoriForms
variable {K : Type} [Field K] [NumberField K] {v : Pl K} (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] {d : ℤ}

theorem vol {R : ℝ} (h : 0 < R) : 0 < μ.real (Metric.closedBall 0 R) :=
  have := (s_GodementJacquet_St_lcF K v).1
  ENNReal.toReal_pos (Metric.measure_closedBall_pos μ _ h).ne' measure_closedBall_lt_top.ne

open Proofs₂.TateDiagonalIntegral in
theorem pD {χ} (hχ : LocalZetaFunction.Chr χ (q v ^ (-d))) : ∃ c₀ R₀ : ℝ, 0 < c₀ ∧ ∀ (z s : ℂ) (R : ℝ) (u : v.adicCompletion K), z ≠ 0 → ‖z * qs v s‖ < 1 → R₀ ≤ R →
    Integrable (fR χ z s R u) μ ∧ (‖u‖ = 1 → ∫ x, fR χ z s R u x ∂μ = c₀ * (z * qs v s) ^ d * (1 - (q v * z * qs v s)⁻¹) / (1 - z * qs v s)) := by
  have B := adelic_analysis_basis_statement K
  have hq := q1 v
  have p := fun e : ℤ => zpow_pos (one_pos.trans hq) e
  obtain ⟨d', c₀, hc, ht⟩ := s_IwahoriForms_St_tate1 K v μ χ _ hχ
  obtain ⟨_, _, R₀, -, hi⟩ := tate_integral_over_large_ball K v μ χ _ hχ
  obtain rfl : d' = d := by
    have O := fun R => character_integral_over_ball K v μ χ _ R 1 hχ
    obtain ⟨ϖ, hϖ⟩ := Proofs₂.WhittakerRayIdentity.exUnif v
    have n : ‖ϖ.val ^ (d - 1)‖ = q v ^ (-(d - 1)) := by rw [norm_zpow, ((B.nrm v _).2.1 1).1 hϖ, ← _root_.zpow_mul, neg_one_mul]
    obtain ⟨y, y1, hy⟩ := hχ.non _ ((zpow_lt_zpow_right₀ hq (by omega)).trans_eq n.symm)
    have i := integral_sub (O (q v ^ (-(d - 1)))).1 (O (q v ^ (-d))).1
    rw [(O _).2, (O _).2, if_neg fun h => hy (by simpa using h _ (norm_mul_le_of_le n.le y1 |>.trans_eq (mul_one _))), if_pos fun x h => hχ.one _ (by simpa using h),
      integral_congr_ae (g := (ValuationShell v (d - 1)).indicator fun x => χ (1 * x)) (.of_forall fun x => ?_), integral_indicator (sh_meas B v _), ValuationShell, ht 1 _ norm_one] at i
    · have := vol μ (p (-d))
      have := mul_pos (mul_pos hc (p (-(d - 1)))) (sub_pos.2 (inv_lt_one_of_one_lt₀ hq))
      split_ifs at i <;> norm_cast at i <;> linarith
    · by_cases h : x ∈ ⋃ e, ValuationShell v e
      · obtain ⟨e, h⟩ := Set.mem_iUnion.1 h
        simp only [Set.indicator, sh_norm B, (sh_norm B).1 h, zpow_le_zpow_iff_right₀ hq, zpow_right_inj₀ (one_pos.trans hq) hq.ne', mul_comm x]
        split_ifs <;> first | omega | simp
      · simp only [sh_union v x h, Set.indicator, sh_norm B, norm_zero, (p _).le, (p _).ne, if_true, if_false, sub_self]
  refine ⟨c₀, max R₀ (q v ^ (1 - d')), hc, fun z s R u hz hX hR => ?_⟩
  have i : Integrable (fR χ z s R u) μ := (hi z s R u hz hX (max_le_iff.1 hR).1).1
  refine ⟨i, fun hu => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ e, ValuationShell v e) fun x hx => by rw [sh_union v x hx, fR, IwahoriForms.dE, if_pos rfl, mul_zero, ite_self], mul_assoc (q v : ℂ)]
  refine (hasSum_integral_iUnion (sh_meas B v) (sh_disj v) i.integrableOn).unique ?_
  have := q0 v
  convert hasSum_shell_closedForm _ hX (mul_ne_zero hz (residueCpow_ne_zero s)) _ this c₀ d' using 2 with e
  rw [setIntegral_congr_fun (sh_meas B v e) (fun x hx => f_sh B hq χ z s hz R u hx), integral_const_mul, ValuationShell, ht u e hu]
  by_cases he : d' - 1 ≤ e
  · rw [kap, if_pos ((zpow_le_zpow_right₀ hq.le (by omega)).trans (max_le_iff.1 hR).2), mul_zpow, _root_.zpow_neg]
    field_simp
  · rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero, mul_zero]

open Proofs₂.PrincipalSeriesZetaIntegral in
theorem psI {n} {α : List ℂ} {f t} (hχ : LocalZetaFunction.Chr (fun x => psi (ev v x)) (q v ^ (-d))) (hlen : α.length = n) (hα : 0 ∉ α) (t0 : t ≠ 0) (t1 : ‖t‖ < 1)
    (hInd : Ind (chU v α) f) (hLj : HasLevelAlong v (MonoidHom.id _) t f) : ∀ᶠ R : ℝ in atTop, ∃ r σ : ℝ, 0 < r ∧ ∀ s : ℂ, σ < s.re → (∀ z ∈ α, ‖z * qs v s‖ < 1) ∧
    HasSum (fun e : ℤ => qe v n s e * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) f 1) (r * α.prod ^ d * qs v s ^ (d * n) * (α.map fun z => (1 - (q v * z * qs v s)⁻¹) / (1 - z * qs v s)).prod * f 1) := by
  have Bs := adelic_analysis_basis_statement K
  have C := adelicAnalysis_aux_three_holds K n
  have := (s_GodementJacquet_St_lcF K v).1
  have L := (s_GodementJacquet_St_lcF2 K v μ inferInstance).cpt n
  obtain ⟨ν, hν⟩ := s_GodementJacquet_St_nu _ n (KO v n) L.1
  set χ : v.adicCompletion K → ℂ := fun x => psi (ev v x)
  have hχc : Continuous χ := (adelic_analysis_additive_character K).2.2.1.comp (Bs.cont.2.2 v).2
  obtain ⟨fc, fm⟩ := s_IwahoriForms_levelFunctionExtensionMeasurable K v n t f t0 hLj
  obtain ⟨B, hB⟩ := L.1.exists_bound_of_continuousOn fc.continuousOn
  have hdet := fun κ hκ => (L.2 κ hκ).2.1
  obtain ⟨c, c0, hM⟩ := matrix_integration_iwasawa K v n μ ν hν
  obtain ⟨c₀, R₀, c₀p, hD⟩ := pD μ hχ
  obtain ⟨R1, hR1⟩ := sr_small (n := n) hχ t0 t1
  obtain ⟨σ, hσ⟩ := exists_norm_mul_qs_lt_one (q1 v) α
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop R1, eventually_gt_atTop 0] with R hRa hRb hRc
  have S0 := sr_pos hχ hχc hν hRc.le
  have e : ∫ κ, (SR χ R n).indicator (fun _ => (1 : ℂ)) κ ∂ν = (∫ κ, (SR χ R n).indicator (fun _ => 1) κ ∂ν : ℝ) := by simp only [← integral_complex_ofReal, Set.indicator, apply_ite ofReal]; rfl
  have S1 := (integral_nonneg fun κ => Set.indicator_nonneg (fun _ _ => zero_le_one) κ).lt_of_ne' (ofReal_ne_zero.1 (e ▸ S0))
  refine ⟨_, σ, mul_pos (mul_pos (mul_pos (inv_pos.2 c0) (pow_pos c₀p n)) (Finset.prod_pos (s := .univ) (f := fun p : Tri n => if p.1.1 = p.1.2 then 1 else μ.real (Metric.closedBall 0 R))
    fun p _ => by split_ifs; exacts [one_pos, vol μ hRc])) S1, fun s hs => ⟨fun z hz => ?_, ?_⟩⟩
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hz
    exact List.getD_eq_getElem α 1 h ▸ hσ s hs i
  have O := fun u => character_integral_over_ball K v μ χ _ R u hχ
  have D : Dat μ χ α R s _ _ := ⟨fun i u => (hD _ s R u (getD_ne α hα i) (hσ s hs i) hRa).1, fun i u => (hD _ s R u (getD_ne α hα i) (hσ s hs i) hRa).2, fun u => (O u).1, fun u => (O u).2⟩
  have hi := joint Bs C hχ (fun _ => (adelic_analysis_additive_character K).2.1 _) hχc.measurable hInd fm hν hdet hB hRc.le D
  obtain ⟨hint, hval⟩ := hM (PrincipalSeriesZetaIntegrand χ f R s) (meas_Hs hχc.measurable fm R s) hi
  have hv := hval.trans (joint_val Bs C hχ hInd hν hdet hRc.le D hi fun κ hκ hS => sr_fix Bs C (reductionTheory_matrix_holds _ n) s_IwahoriForms_St_g1 hInd t1 hLj hκ (hR1 R hRb κ hS))
  rw [← eq_inv_mul_iff_mul_eq₀ (ofReal_ne_zero.2 c0.ne'), prod_a α hlen, prod_list α hlen fun z => z, List.map_id', e] at hv
  convert s_IwahoriForms_St_pS K v n μ f (TruncatedTraceCharacter₂ v n R) s hint using 1
  · rfl
  refine Eq.trans ?_ hv.symm
  push_cast [apply_ite ofReal]
  ring

end Loc
end GeneralLinearForms.EpsilonFactors₂
