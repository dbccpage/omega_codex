import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.RestrictedIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ZetaIntegrals.TrivialCharacter
import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelRightZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions (mg productFunction_vec_eq_ite_prod h0_inv congruenceIndicator_localMatrix_eq_ite integrationDomain_measurableSet d1_meas)
open GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation (mem_congruenceSubgroup_of_norm_eq_one)
open GeneralLinearForms.Proofs₂.GodementJacquetRightSide (avV_meas)
open GeneralLinearForms.Proofs₂.ZetaTrivialCharacter (isChar_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem prod_indicator_congruenceSubgroup (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1) (y : G k n) :
    ∏ u ∈ S, IK u (pv u M.val) (mg u y) = if ∀ u ∈ S, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0 := by
  rw [Finset.prod_congr rfl fun u hu => by rw [congruenceIndicator_localMatrix_eq_ite hb u _ (hM u hu)], Finset.prod_ite_zero]
  simp

theorem schwartzBruhat_indicator_eq_ite (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1) (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    AdelicProductTestFunction S (fun u => IK u (pv u M.val)) b (MatrixZetaIntegrals.vec y.val) = if y ∈ AvV S n M then AdelicProductTestFunction S (fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) else 0 := by
  rw [productFunction_vec_eq_ite_prod, productFunction_vec_eq_ite_prod, prod_indicator_congruenceSubgroup hb S M hM y]
  by_cases h : ∀ u ∈ S, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)
  · rw [if_pos h, if_pos (show y ∈ AvV S n M from h)]; simp
  · rw [if_neg h, mul_zero, if_neg (show ¬ y ∈ AvV S n M from h)]; simp

theorem levelDomain_meas (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : MeasurableSet (AdelicPrincipalCongruenceSet n M : Set (G k n)) := by
  have := d1_meas hb hc ∅ M M
  simpa using this

theorem step5 [AdeleTopologyProperties k] (hbas : AdelicAnalysis.St_bas) (hc : St_cmp) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1)
    (hMd : ∀ u ∉ S, ‖pv u M.val‖ = 1) (b : (Fin (n * n) → EE k) → ℂ) (Pj : G k n → ℂ) (w : ℂ) :
    ∫ y in IntegralAwayFrom S, (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ S, IK u (pv u M.val) (mg u y)) * (Pj y * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
      ∫ y in AdelicPrincipalCongruenceSet n M, b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Pj y * exp (w * lnd y) ∂Measure.haar := by
  have hb := hbas k
  have hsub : (AdelicPrincipalCongruenceSet n M : Set (G k n)) ⊆ IntegralAwayFrom S := fun y hy u _ => (hy u).1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (integrationDomain_measurableSet hb (hc k n) _) hsub (fun y hy => by
    rw [prod_indicator_congruenceSubgroup hb S M hM y, if_neg (fun h => hy.2 fun u => by
      by_cases hu : u ∈ S
      · exact h u hu
      · exact mem_congruenceSubgroup_of_norm_eq_one hbas hc u _ (hMd u hu) _ (hy.1 u hu))]; simp)]
  refine setIntegral_congr_fun (levelDomain_meas hb (hc k n) M) fun y hy => ?_
  show (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ S, IK u (pv u M.val) (mg u y)) * (Pj y * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det y)) * exp (w * lnd y) = _
  rw [prod_indicator_congruenceSubgroup hb S M hM y, if_pos (fun u _ => hy u)]
  simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_mc → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.ZetaIntegralEulerProduct → LocalZetaFunction.CongruenceIndicatorIsTestFunction → GeneralLinearForms.FunctionalEquationLevel.ZetaIntegralEvaluationAnyLevel := by
  intro hbas _ hc hlcF hmc hsbI hsbE hik k _ _ _ n S M g φ b s w L hn hvec hM bC hdec hs hw hL
  have hb := hbas k
  have hMc := hmc k n S M g φ hn hvec
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwre : (n : ℝ) * n + 1 < w.re := by
    rw [hw]; simp; linarith
  have hs1 : 1 < s.re := by nlinarith
  have hch : ∀ u : Pl k, IsUnramifiedWithValueAt (1 : (Ad k)ˣ →* ℂ) u ((1 : Pl k → ℂ) u) := fun u t j _ => by simp
  have hTs : ∀ u ∈ S, (IK u (pv u M.val) : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := by
    intro u h
    obtain ⟨μ₀, hμ₀⟩ := (hlcF k u).2.1
    have hne : pv u M.val ≠ 0 := by
      intro h0
      have h1 : pv u M.val * pv u (M⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (@hik k _ _ u n μ₀ hμ₀ (pv u M.val) hne (hM u h)).1
  have hint := (hsbI k n S (fun u => IK u (pv u M.val)) b 1 _ w hTs bC hdec (by simp) hMc.bc hwre).1
  have hJ : ∀ y : G k n, AdelicProductTestFunction S (fun u => IK u (pv u M.val)) b (MatrixZetaIntegrals.vec y.val) * TranslatedInnerProduct φ φ y * exp (w * lnd y) =
      if ∀ u ∉ S, MatrixZetaIntegrals.Inv (gv u y) then (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ S, IK u (pv u M.val) (mg u y)) * (TranslatedInnerProduct φ φ y * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det y)) * exp (w * lnd y) else 0 := by
    intro y
    rw [productFunction_vec_eq_ite_prod]
    split_ifs <;> simp
  have h1 : ∫ y in AvV S n M, AdelicProductTestFunction S (fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) * TranslatedInnerProduct φ φ y * exp (w * lnd y) ∂Measure.haar =
      ∫ y : G k n, AdelicProductTestFunction S (fun u => IK u (pv u M.val)) b (MatrixZetaIntegrals.vec y.val) * TranslatedInnerProduct φ φ y * exp (w * lnd y) ∂Measure.haar := by
    rw [← integral_indicator (avV_meas hb (hc k n) S M)]
    congr 1
    funext y
    rw [Set.indicator_apply, schwartzBruhat_indicator_eq_ite hb S M hM]
    split_ifs <;> simp
  rw [h1]
  simp only [Units.val_one, one_mul] at hint
  simp only [hJ] at hint ⊢
  rw [hsbE k n S M g (TranslatedInnerProduct φ φ) 1 1 (fun y => b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ S, IK u (pv u M.val) (mg u y)) s w L hMc isChar_one
    (fun u hu => ⟨hch u, (hvec.loc u hu).1.1, (hvec.loc u hu).2.1, (hvec.loc u hu).2.2⟩)
    (fun u hu x y => h0_inv (hc k n) S _ b u hu x y) hs1 hw hint hL,
    step5 hbas hc S M hM (fun u hu => hvec.lev.1.2.2 u hu) b (TranslatedInnerProduct φ φ) w]
  rfl

end GeneralLinearForms.Proofs₂.LevelRightZetaIntegral
