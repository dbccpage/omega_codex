import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalPeriods.PeriodInvariance
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.ProductMeasureFubini
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerRightTranslates₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini

theorem localPeriodFactorisation_of_productFubini (hW : ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.W2) (hG : ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.GeneralLinearFubiniProduct) (hH9 : ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.Hilbert90CutoffProduct) (hP : PhiFac) (hBL : BarLoc) (hI : PerInvB) :
    ArtinGalois.AutomorphicHeckeAnalysis.Mz.XLocY := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.XLocY ArtinGalois.AutomorphicHeckeAnalysis.Mz.Loc9Y
  intro hUm hWc hFix hAd hFV hSp hUnf hPer hH k _ _ k' L K _ _ hS T gc hB g n O hn
  have hCS : ConjStd := hH.2.2.2.1
  have hSC : SysCen := hH.2.2.2.2.2.1
  have hFVB : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB := fun k _ _ g N => hFV hH k g N
  obtain ⟨d, hd, c₀, κ₁, hc₀⟩ := hUnf hH k k' L K hS T gc hB g n O hn
  obtain ⟨κW, hκW⟩ := hW hUm hWc hFix hFVB hSC hCS k k' L K hS T gc hB g n O hn
  obtain ⟨μw, hμw, hGE⟩ := hG hAd k g (2 * n + 1)
  refine ⟨max κ₁ κW, fun κ hκ Tw hTw S hSY => ?_⟩
  obtain ⟨νH, hνH, CW, hCW⟩ := hκW κ (le_of_max_le_right hκ) Tw hTw S hSY d hd
  obtain ⟨βI, βv, κv, hβloc, hcut, hinv⟩ := hH9 hFix hSC hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY νH hνH μw hμw
  obtain ⟨ΦI, hΦ⟩ := hP hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY
  obtain ⟨c, hc⟩ := hPer hH k k' L K hS T gc hB g n O hn κ Tw hTw S hSY d hd
  obtain ⟨κG, μI, hfub⟩ := hGE (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S)
  refine ⟨c₀ * CW * κG * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, κv v,
    fun Wi => ∫ m, (βI m : ℂ) * ΦI m * conj (c (fun m' => Wi (fun w => m' w * m w))) ∂μI,
    fun i τ π φ Wi Wf hM hIs hGd hFW hIM => ?_⟩
  rw [hc₀ κ (le_of_max_le_left hκ) Tw hTw S i τ φ hIs, hCW _ hcut i τ φ hIs hGd]
  let F : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) → ℂ := fun m =>
    (βI m : ℂ) * ΦI m * conj (c (fun m' => Wi (fun w => m' w * m w)))
  let f : (places k).V → RamanujanSelberg.G k (2 * n + 1) → ℂ := fun v y =>
    (βv v y : ℂ) * locΦ S i v (g.act 1 y) * conj (locPhi g v Wf (g.act 1 y))
  have hloc : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, LocalAt v (f v) := by
    intro v hv y y' h1 h2
    have ha : ∀ w : RamanujanSelberg.Pl k, w = v.1 → cpt w (g.act 1 y) = cpt w (g.act 1 y') := fun w hw =>
      cpt_act_local hBL hCS g v w hw y y' h1 h2
    simp only [f, locΦ, locPhi, hβloc v hv y y' h1 h2]
    split_ifs with hs
    · rw [ha _ (g.hs v hs).1]
    · rw [ha _ (g.hi v hs).1]
  have key : ∀ y, ((βI (fun w => cI w y) * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, βv v y) * IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y : ℝ) : ℂ) * PeriodIntegrand S d i φ y =
      conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * (F (fun w => cI w y) * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, f v y) * (IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y : ℂ)) := by
    intro y
    by_cases hK : IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y = 1
    · have hy := cpt_mem_KO_of_integralOffPlacesIndicator_eq_one hK
      have hper := hc i τ π (rt φ y) (shI Wi y) (shF Wf y) hM (inSp_rightTranslate hSp hIs y) (translateOfKFinite_rightTranslate hIs hGd.1 y)
        (whittakerFactorisation_rightTranslate hFW y) (mem_localModel_rightTranslate hIM hy)
      have hinvy := hI (hH.2.2.2.2.2.2.2.2.2.2.2.1) (hH.2.2.2.2.2.2.2.2.2.2.2.2.1) hSC hCS hSp k k' L K hS T gc hB g n O hn κ Tw hTw S hSY d hd c hc i τ π φ Wi Wf hM hIs hGd hFW hIM y hK
      simp only [PeriodIntegrand, F, f]
      rw [hΦ i y hK, hper, hinvy, hK]
      simp only [map_mul, map_prod, Finset.prod_mul_distrib]
      push_cast
      rw [show shI Wi y = fun m' => Wi (fun w => m' w * cI w y) from rfl]
      ring
    · rw [integralOffPlacesIndicator_eq_zero_of_ne_one hK]
      simp
  simp_rw [key]
  rw [integral_const_mul, hfub F f hloc, Finset.prod_congr rfl fun v hv => hinv i τ Wf hIM v hv, Finset.prod_mul_distrib]
  ring
end ArtinGaloisProofs.WhittakerRightTranslates₂
