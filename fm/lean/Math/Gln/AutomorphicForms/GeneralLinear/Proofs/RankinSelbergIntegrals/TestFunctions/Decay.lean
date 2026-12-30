import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.CoefficientBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.CuspidalFunctionDecay → St_fDec := by
  intro _ _ hln havg hmat hom hco _ hde k _ _ _ m n h X η w₀ M₁ t' e hm0 hι hη hcu descentField1 hsm hlev
  obtain ⟨C₀, hC₀⟩ := hde k n w₀ M₁ n (by omega) hcu hsm hlev
  have hl := hln k
  have hmA := hmat (Ad k) n
  have ho := hom k n
  set j : Fin n := ⟨m, h⟩ with hj
  set K : ℝ := n * (lnd (tau m t') - n * ln (t' j)) with hK
  refine ⟨max (|C₀| * Real.exp K) (n * n * e), fun S M T hM hT _ g => ?_⟩
  obtain ⟨J, _, y, c, rfl, hc1, hy⟩ := hT
  have hB : ∀ u, IsUnipotentTrivialColumns₂ (m + 1) u → ∀ i, ‖w₀ (u * up h.le g * tau m t' * y i)‖ ≤
      |C₀| * Real.exp K * Real.exp (n * lnd g - n * n * e * ln M) := by
    intro u hu i
    set z : (Ad k)ˣ := (M ^ e * t' j)⁻¹ with hz
    set W : G k n := blockScalarDiagonal n z * (u * up h.le g * tau m t' * y i) with hW
    have hk : W.inv *ᵥ Pi.single j 1 = (y i).inv *ᵥ Pi.single j (M ^ e).val := key hmA h g u (y i) t' (M ^ e) hu
    have hra : ra (Pi.single j (1 : k)) = (Pi.single j 1 : Fin n → Ad k) := by
      funext a
      simp only [ra, Pi.single_apply]
      split_ifs <;> simp
    have hξ : ∃ ξ : NonzeroVector k n, ∀ a, (W.inv *ᵥ ra ξ.1) a ∈ box 1 := by
      refine ⟨⟨Pi.single j 1, fun h0 => ?_⟩, fun a => ?_⟩
      · have := congrFun h0 j
        simp at this
      · rw [hra, hk, mv_apply]
        constructor
        · rw [map_mul, infinitePart_inv_apply_of_infiniteComponent_eq_one _ (hy i).1, (L_c69.isModulus_pow₂ hM e).1, mul_one]
          split_ifs
          · exact RankinSelbergFieldExtension.norm_one_le
          · simp
        · have := (hy i).2.2.2 a j
          rw [hι] at this
          rw [mul_comm]; exact this
    have h1 := hC₀ W hξ
    have h2 : ‖w₀ W‖ = ‖w₀ (u * up h.le g * tau m t' * y i)‖ := by
      rw [hW, descentField1, norm_mul, hη.abs, one_mul]
    have h3 : lnd W = n * (-(e * ln M + ln (t' j))) + (lnd g + lnd (tau m t')) := by
      have hup : lnd (up h.le g : G k n) = lnd g := by unfold lnd; rw [(hmA.up m h.le g).1]
      rw [hW, ho.lnd.2.1, ho.lnd.2.1, ho.lnd.2.1, ho.lnd.2.1, logNormDet_scalar₃ hl hmA, hz, UnipotentMeasureConjugation.ideleLogNorm_inv₃ hl, hl.mul, ideleLogNorm_pow_eq_mul₂ hl,
        IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ hl hmA u hu.1, IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ hl hmA (y i) (hy i).2.2.1, hup]
      ring
    rw [← h2]
    refine h1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have h4 : (n : ℝ) * lnd W = K + (n * lnd g - n * n * e * ln M) := by rw [h3, hK]; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have h1 : ‖co X.c m (RightTranslationOperator₂ (tau m t') ((∑ i, c i • RightTranslationOperator₂ (y i)) w₀)) (up h.le g)‖ ≤
      |C₀| * Real.exp K * Real.exp (n * lnd g - n * n * e * ln M) := by
    refine co_le havg hmA (hco k n X.c) _ _ n m (by omega) _ fun u hu => ?_
    have e1 : (RightTranslationOperator₂ (tau m t') ((∑ i, c i • RightTranslationOperator₂ (y i)) w₀)) (u * up h.le g) =
        ∑ i, c i * w₀ (u * up h.le g * tau m t' * y i) := by
      simp [RightTranslationOperator₂]
    rw [e1]
    calc ‖∑ i, c i * w₀ (u * up h.le g * tau m t' * y i)‖
        ≤ ∑ i, ‖c i‖ * (|C₀| * Real.exp K * Real.exp (n * lnd g - n * n * e * ln M)) :=
          norm_sum_le_of_le _ fun i _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB u hu i) (norm_nonneg _)
      _ = (∑ i, ‖c i‖) * (|C₀| * Real.exp K * Real.exp (n * lnd g - n * n * e * ln M)) := by rw [Finset.sum_mul]
      _ ≤ 1 * (|C₀| * Real.exp K * Real.exp (n * lnd g - n * n * e * ln M)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = _ := one_mul _
  refine h1.trans ?_
  have hL : ln M ≤ 0 := L_c69.logNorm_nonpos_of_isModulus hl hM
  have hC : (n * n * e : ℝ) ≤ max (|C₀| * Real.exp K) (n * n * e) := le_max_right _ _
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (le_trans (by positivity) (le_max_left _ _))
  have := mul_le_mul_of_nonpos_right hC hL
  linarith

end GeneralLinearForms.Proofs₂.TestFunctionDecay
