import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.IntegrandValues
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.Density
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter (torusChar_multiplicative torusChar_trivial_on_congruence e0Spec)

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → ReflectionMatrixIdentities → AdditiveCharacterSphereIntegral → St_N → IntertwinerMapsPrincipalSeries → LocalZetaFunction.TwistedUnipotentMeanFiniteSum → LocalZetaFunction.WhittakerFunctionalExists → LocalZetaFunction.WhittakerFunctionalUniqueLinear → LocalZetaFunction.St_e0 → IntertwinerWhittakerTestVector := by
  intro bas chrc mat lcF _ _ _ _ _ _ _ _ nu nrE _ wlS _ _ mx gs N Ni nuF _ _ e0 k _ _ v n c μ _ hM c0
  obtain ⟨d, hd⟩ := gs k v c μ hM c0
  refine ⟨d, fun A C a b hlen h0 => ?_⟩
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have Bs := bas k
  have hq := q_gt v
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < q v).ne'
  have hi : A.length + 1 < n := by
    rw [← hlen]; simp
  have ga : (A ++ a :: b :: C).getD A.length 1 = a := by
    rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  have gb : (A ++ a :: b :: C).getD (A.length + 1) 1 = b := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp
  have a0 : a ≠ 0 := fun e => h0 (by simp [e])
  have b0 : b ≠ 0 := fun e => h0 (by simp [e])
  obtain ⟨ρ, hch⟩ := chrc k v c c0
  obtain ⟨t₁, t0, tρ, t1⟩ := GeneralLinearForms.Proofs₂.LocalTestFunctionDecomposition.small Bs v ρ hch.pos
  have hx : chX v (fun _ => 1) (A ++ a :: b :: C) = IwahoriForms.chU v (A ++ a :: b :: C) := by
    funext i t; simp [chX]
  have hCM : ChM v (IwahoriForms.chU v (A ++ a :: b :: C)) := hx ▸ torusChar_multiplicative v (fun _ => 1) _ h0
  have hC1 : IsTrivialOnOneUnits v t₁ (IwahoriForms.chU v (A ++ a :: b :: C)) := hx ▸ torusChar_trivial_on_congruence bas v (fun _ => 1) _ t₁ t1 (fun _ _ _ => rfl)
  obtain ⟨⟨U, hU, hCT⟩, hLj⟩ := e0Spec (n := n) nrE e0 v t₁ t0 t1 _ hCM hC1
  set F := E0 (n := n) v t₁ (IwahoriForms.chU v (A ++ a :: b :: C)) with hFd
  have hIL : IsInducedOfLevel v (A ++ a :: b :: C) t₁ F := ⟨hCT.ind, hLj⟩
  obtain ⟨hIL', -, -⟩ := Ni k v n μ A C a b t₁ F hM hlen h0 t0 hIL
  set F' := NormalisedIntertwiningOperator v μ A.length (a / b) F with hF'
  have w1 := wlS k v n c _ t₁ F c0 t0 hIL
  have w2 := wlS k v n c _ t₁ F' c0 t0 hIL'
  have hFc : Continuous F := w1.2.2.2.1
  obtain ⟨r₁, h₁⟩ := w1.1 1
  obtain ⟨r₂, h₂⟩ := w2.1 1
  simp only [mul_one] at h₁ h₂
  set r := max (max r₁ r₂) (max 0 (1 - d)) with hr
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr2 : r₂ ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hr0 : 0 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrd : 1 - d ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨J, hJ, hJc⟩ := (nrE k v n).1 r
  obtain ⟨ν, hν⟩ := nu _ n J hJc
  have hJU : ∀ y ∈ J, Uni y := fun y hy => ((hJ y).1 hy).1
  have hUJ : U ≤ J := fun y hy => (hJ y).2 ⟨((hU y).1 hy).1, fun p s hps => (((hU y).1 hy).2 p s hps.ne).trans (t1.le.trans
    (one_le_zpow₀ hq.le (mul_nonneg hr0 (by have : p.val < s.val := hps; omega))))⟩
  obtain ⟨e, -, -, he⟩ := nuF k v n c t₁ J ν c0 t0 hJU hJc hν
  have hE := rootElement_aux_ne Bs (c := c) hCT hU hFc hν hJU fun x hx => hch.one x (hx.trans tρ.le)
  have e₁ : PrincipalSeriesWhittakerFunction v c F 1 = (q v : ℂ) ^ (r * dN n) * eN v c ν F (wl n) := (h₁ r hr1 J ν hJ hν).symm
  have e₂ : PrincipalSeriesWhittakerFunction v c F' 1 = (q v : ℂ) ^ (r * dN n) * eN v c ν F' (wl n) := (h₂ r hr2 J ν hJ hν).symm
  refine ⟨t₁, F, t0, hIL, by rw [e₁]; exact mul_ne_zero (zpow_ne_zero _ hqc) hE, ?_⟩
  show PrincipalSeriesWhittakerFunction v c F' 1 = _
  rw [e₁, e₂]
  choose j₀ hj₀ using fun y => N k v n μ A.length t₁ (wl n * y) hM hi t0
  obtain ⟨M, hMj⟩ := (e.support.image j₀).exists_le
  set j := max d M with hj
  have hNF : ∀ y ∈ e.support, F' (wl n * y) = (1 - a / b) * ∫ z in {z : v.adicCompletion k | ‖z‖ ≤ (q v : ℝ) ^ j}, F (sI A.length * uI A.length z * (wl n * y)) ∂μ + (a / b) ^ (j + 1) * (1 - 1 / (q v : ℂ)) * F (wl n * y) := by
    intro y hy
    have := hj₀ y _ F hlen h0 hIL j ((hMj _ (Finset.mem_image_of_mem _ hy)).trans (le_max_right _ _))
    rw [ga, gb] at this
    exact this.symm
  set G : v.adicCompletion k → ℂ := fun z => ∑ y ∈ e.support, e y * F (sI A.length * uI A.length z * (wl n * y)) with hG
  have hc1 : ∀ y, Continuous fun z : v.adicCompletion k => e y * F (sI A.length * uI A.length z * (wl n * y)) := fun y =>
    continuous_const.mul (hFc.comp ((continuous_const.mul (simpleRootElement_continuous _)).mul continuous_const))
  have hGc : Continuous G := continuous_finsetSum _ fun y _ => hc1 y
  have hGe : ∀ z, G z = eN v c ν F (sI A.length * uI A.length z * wl n) := by
    intro z
    rw [he F hLj]
    simp only [hG, act, Finsupp.sum, mul_assoc]
  have hEe : eN v c ν F (wl n) = ∑ y ∈ e.support, e y * F (wl n * y) := by
    rw [he F hLj]; rfl
  have hb : {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j} = Metric.closedBall 0 ((q v : ℝ) ^ j) := by
    ext z; simp
  have key : eN v c ν F' (wl n) = (1 - a / b) * ∫ z in {z : v.adicCompletion k | ‖z‖ ≤ (q v : ℝ) ^ j}, G z ∂μ + (a / b) ^ (j + 1) * (1 - 1 / (q v : ℂ)) * eN v c ν F (wl n) := by
    rw [he F' hIL'.2, hEe, hG, integral_finsetSum _ fun y _ => by
      show IntegrableOn _ _ μ
      rw [hb]; exact (hc1 y).continuousOn.integrableOn_compact (isCompact_closedBall _ _)]
    show ∑ y ∈ e.support, e y * F' (wl n * y) = _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hNF y hy, integral_const_mul]
    ring
  obtain ⟨g1, g2⟩ := integrand_simpleReflection_value (c := c) mx mat Bs hch hCT hUJ hJ hν hi
  rw [ga, gb] at g1
  have fin := ball_integral_add_shell_term_eq Bs μ ((lcF k v).2.2 μ inferInstance).1 c d hd G hGc (a / b) (eN v c ν F (wl n)) (div_ne_zero a0 b0) r (by omega)
    (fun z l hz hl => by rw [hGe]; exact g1 z l hz hl) (fun z z0 hz => by rw [hGe]; exact g2 z z0 hz) j (le_max_left _ _)
  rw [key, fin]
  field_simp

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
