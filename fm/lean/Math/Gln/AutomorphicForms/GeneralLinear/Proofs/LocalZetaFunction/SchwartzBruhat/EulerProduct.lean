import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.ArchimedeanInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.LocalEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzBruhatEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.AsaiPeriod GeneralLinearForms.Proofs₂.ArchimedeanEntryBound GeneralLinearForms.Proofs₂.FinitePlaceFactorisation GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall

theorem main : AdelicAnalysis.St_bas → MatrixZetaIntegrals.St_eul → MatrixZetaIntegrals.TamagawaUnramifiedZeta → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → ZetaIntegralEulerProduct := by
  intro hbas heul htam hcmp hq _ _ _ _ _ _ _ k _ _ _ n P M' g F χ e H₀ s w L hMc hχ hloc hH₀ hs hw hint hL
  have hp : TwistsAndConjugates.UniformiserAndDetCompatibility := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.main
  have hmuv : LocalSphericalIntegrals.LocalHaarMeasureProperties := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.main hq hbas
  have hln : AdelicAnalysis.AllIdeleLogNormProperties := GeneralLinearForms.Proofs₂.IdeleLogNorm.main hq hbas
  have hb := hbas k
  have hc := hcmp k n
  have op_add₂ : ∀ a b : G k n, lnd (a * b) = lnd a + lnd b := fun a b => by unfold lnd; rw [map_mul, (hln k).mul]
  have st := heul k n P _ (fun v => (eulerFactorPolynomial (g v) (e v * qs v s))⁻¹) L hint (fun v hv => by
    obtain ⟨ϖ, ω, hϖ, hZ, hFa⟩ := hMc.loc v hv
    obtain ⟨hch, h1, h2, h3⟩ := hloc v hv
    refine ⟨fun x => if Inv x then ω x * (e v * qs v w) ^ od (GeneralLinearGroup.det x).val else 0, fun x y hy => ?_, ?_⟩
    · have e1 : χ (GeneralLinearGroup.det (finitePlaceEmbedding v x * y)) = e v ^ od (GeneralLinearGroup.det x).val * χ (GeneralLinearGroup.det y) := by
        rw [map_mul, map_mul, det_jFin hp]; congr 1; exact character_localIdele_eq_zpow_order hmuv hch _
      have e2 : exp (w * lnd (finitePlaceEmbedding v x * y)) = qs v w ^ od (GeneralLinearGroup.det x).val * exp (w * lnd y) := by
        rw [op_add₂, Complex.ofReal_add, mul_add, Complex.exp_add, exp_logNormDet_finiteEmbedding_eq_normPower_zpow hq hb (hcmp k 1) hp hmuv]
      have cd : (∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u (finitePlaceEmbedding v x * y))) ↔ Inv x ∧ ∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u y) := by
        constructor
        · intro h
          refine ⟨(inv_iff hc x _ hy).1 (by have := h v hv; rwa [gv_jFin_mul_self hc] at this), fun u hu => ?_⟩
          by_cases huv : u = v
          · subst huv; exact fun a b => ((hc.ko u _).1 hy a b).1
          · have := h u hu; rwa [gv_jFin_mul_of_ne hc x y huv] at this
        · rintro ⟨h1, h2⟩ u hu
          by_cases huv : u = v
          · subst huv; rw [gv_jFin_mul_self hc]; exact (inv_iff hc x _ hy).2 h1
          · rw [gv_jFin_mul_of_ne hc x y huv]; exact h2 u hu
      simp only [cd, hH₀ v hv, fa hc hFa hZ.1.1 hZ.2.2 y hy x, e1, e2]
      by_cases i1 : Inv x
      · by_cases i2 : ∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u y)
        · rw [if_pos ⟨i1, i2⟩, if_pos i1, if_pos i2, mul_zpow]; ring
        · rw [if_neg (fun h => i2 h.2), if_neg i2, mul_zero]
      · rw [if_neg (fun h => i1 h.1), if_neg i1, zero_mul]
    · have := eul_fac hq hmuv htam hχ hch hϖ hZ h1 h2 h3 s w hs hw
      rwa [eul_tw] at this) hL
  rw [st]
  congr 1
  refine setIntegral_congr_fun (isClosed_KS hc P).measurableSet fun y hy => ?_
  exact if_pos fun u hu a b => ((hc.ko u _).1 (hy u hu) a b).1

end GeneralLinearForms.Proofs₂.SchwartzBruhatEulerProduct
