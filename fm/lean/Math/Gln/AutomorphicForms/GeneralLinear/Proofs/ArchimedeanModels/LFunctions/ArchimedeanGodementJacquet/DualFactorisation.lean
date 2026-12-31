import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.RightSide
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions (mg productFunction_vec_eq_ite_prod integrand_invariant_congruenceSubgroup h0_inv)
open GeneralLinearForms.Proofs₂.GodementJacquetRightSide

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_mc → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.SchwartzBruhatProductContinuous → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.ZetaIntegralEulerProduct → LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.CharacterTrivialOnUnitIdeles → LocalZetaFunction.St_idx → GeneralLinearForms.ArchimedeanModels.GlobalZetaIntegralFactorisation := by
  intro hbas hln hc hlcF hmc _ _ _ hsbI hsbE hik hchP hidx k _ _ _ n μ T M N χ e ζ hn htw
  have hb := hbas k
  obtain ⟨κ, hκ, hI⟩ := hidx k n T M N htw.lv
  refine ⟨κ, hκ, ?_⟩
  have key : ∀ S : Finset (Pl k), S = ∅ ∪ T → ∀ (g : Sys k) (φ : G k n → ℂ) (b : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ), MatrixZetaIntegrals.Vec S M g φ → Continuous b → GeneralLinearForms.ArchimedeanModels.RDe b →
      ∀ s w L : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
      ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction S (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar = κ * L * LocalZetaFunction.A0 M b φ w := by
    intro S hS g φ b hvec bC hdec s w L hs hw hL
    subst hS
    have hM : ∀ u ∈ (∅ : Finset (Pl k)), ‖pv u M.val‖ < 1 := fun u hu => absurd hu (Finset.notMem_empty u)
    have eP : (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ fun _ _ => 1 : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) = SeveralPlaceTestFunctions ∅ T M N χ (fun u => IK u (pv u M.val)) := by
      funext u; unfold SeveralPlaceTestFunctions; simp
    rw [eP]
    have hMc := hmc k n (∅ ∪ T) M g φ hn hvec
    have hTs := localTestFunction_mem_testFunctions (n := n) hlcF hik ∅ T htw.dj.1 M N hM χ htw.ts
    have hBc : Bc (fun y : G k n => TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) := by
      obtain ⟨C, hC⟩ := hMc.bc.2
      refine ⟨hMc.bc.1.mul (htw.ch.cont.comp GeneralLinearForms.Proofs₂.PairingPeriod.det_cont), C, fun y => ?_⟩
      rw [norm_mul, htw.ch.abs, mul_one]; exact hC y
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hwre : (n : ℝ) * n + 1 < w.re := by
      rw [hw]; simp; linarith
    have hint := (hsbI k n (∅ ∪ T) (SeveralPlaceTestFunctions ∅ T M N χ (fun u => IK u (pv u M.val))) b 1 _ w hTs bC hdec (by simp) hBc hwre).1
    have hJ : ∀ y : G k n, AdelicProductTestFunction (∅ ∪ T) (SeveralPlaceTestFunctions ∅ T M N χ (fun u => IK u (pv u M.val))) b (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) =
        if ∀ u ∉ ∅ ∪ T, MatrixZetaIntegrals.Inv (gv u y) then (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ ∅ ∪ T, SeveralPlaceTestFunctions ∅ T M N χ (fun u => IK u (pv u M.val)) u (mg u y)) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) else 0 := by
      intro y
      rw [productFunction_vec_eq_ite_prod]
      split_ifs <;> simp
    simp only [Units.val_one, one_mul] at hint
    simp only [hJ] at hint ⊢
    have h2 := hsbE k n (∅ ∪ T) M g (TranslatedInnerProduct φ φ) χ e (fun y => b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ ∅ ∪ T, SeveralPlaceTestFunctions ∅ T M N χ (fun u => IK u (pv u M.val)) u (mg u y)) s w L hMc htw.ch
      (fun u hu => ⟨htw.un u hu, (hvec.loc u hu).1.1, (hvec.loc u hu).2.1, (hvec.loc u hu).2.2⟩)
      (fun u hu x y => h0_inv (hc k n) (∅ ∪ T) _ b u hu x y) (by nlinarith) hw hint hL
    rw [h2, step5 hb hc hchP ∅ T htw.dj.1 M N hM (fun u hu => hvec.lev.1.2.2 u (by simpa using hu)) htw.lv χ e ζ htw.ch htw.tr htw.atv htw.un b (TranslatedInnerProduct φ φ) w,
      hI _ (fun l _ x hx y => integrand_invariant_congruenceSubgroup hb hc hln M b (TranslatedInnerProduct φ φ) hMc.lev w l x hx y)]
    unfold A0
    ring
  exact key T (by simp)

end GeneralLinearForms.Proofs₂.DualFactorisation
