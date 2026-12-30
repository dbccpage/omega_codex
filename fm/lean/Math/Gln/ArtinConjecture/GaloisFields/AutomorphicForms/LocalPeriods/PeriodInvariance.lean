import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalPeriods.RightTranslates
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.PeriodInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerRightTranslates₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
variable {k : Fld} [NumberField k] [IsCMField k]

theorem cpt_act_local (hB : BarLoc) (hC : ConjStd) (g : GlobalChoices k) {N : ℕ} (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w = v.1)
    (y y' : RamanujanSelberg.G k N) (h1 : cpt v.1 y = cpt v.1 y') (h2 : cpt (conjOf v.1) y = cpt (conjOf v.1) y') :
    cpt w (g.act 1 y) = cpt w (g.act 1 y') := by
  subst hw
  simp only [GlobalChoices.act, mul_one, map_mul, map_inv, h1, hB hC k g N v.1 y y' h2]

theorem cpt_mem_KO_of_integralOffPlacesIndicator_eq_one {E : Finset (places k).V} {N : ℕ} {y : RamanujanSelberg.G k N} (h : IntegralOffPlacesIndicator E y = 1) :
    ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1) → cpt w y ∈ RamanujanSelberg.KO w N := by
  unfold IntegralOffPlacesIndicator at h
  split_ifs at h with hc
  · exact hc
  · norm_num at h

theorem integralOffPlacesIndicator_eq_zero_of_ne_one {E : Finset (places k).V} {N : ℕ} {y : RamanujanSelberg.G k N} (h : IntegralOffPlacesIndicator E y ≠ 1) : IntegralOffPlacesIndicator E y = 0 := by
  unfold IntegralOffPlacesIndicator at h ⊢
  split_ifs at h ⊢ with hc
  · exact absurd rfl h
  · rfl

theorem perInvB_of (hPH : PeriodLeftTranslationInvariant) (hL : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.Lift) : PerInvB := by
  intro hIn hTr hSC hCS hSp k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S hSY d hd c hc i τ π φ Wi Wf hM hIs hGd hFW
    hIM y hK
  obtain ⟨h, hhGF, hhI, hhK, hhloc⟩ := hL hCS k g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y hK
  have e1 := hc i τ π (rt φ y) (shI Wi y) (shF Wf y) hM (inSp_rightTranslate hSp hIs y) (translateOfKFinite_rightTranslate hIs hGd.1 y) (whittakerFactorisation_rightTranslate hFW y)
    (mem_localModel_rightTranslate hIM (cpt_mem_KO_of_integralOffPlacesIndicator_eq_one hK))
  have e2 := hc i τ π (rt φ (h * y)) (shI Wi (h * y)) (shF Wf (h * y)) hM (inSp_rightTranslate hSp hIs (h * y))
    (translateOfKFinite_rightTranslate hIs hGd.1 (h * y)) (whittakerFactorisation_rightTranslate hFW (h * y)) (mem_localModel_rightTranslate hIM (cpt_mem_KO_of_integralOffPlacesIndicator_eq_one hhK))
  have e3 := hPH hIn hTr hSC hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY d hd i τ φ hIs hGd h hhGF y
  have hsh : shI Wi (h * y) = shI Wi y := by
    funext m
    simp only [shI, archimedeanComponent_mul, hhI, one_mul]
  rw [← e1, ← e3, e2, hsh, Finset.prod_congr rfl fun v hv => hhloc Wf v hv]

theorem localPeriodFactorisation_of_adelicFubini (hW : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.W) (hG : GeneralLinearAdelicFubini) (hH9 : Hilbert90Cutoff) (hP : PhiFac) (hBL : BarLoc) (hI : PerInvB) :
    ArtinGalois.AutomorphicHeckeAnalysis.Mz.XLocY := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.XLocY ArtinGalois.AutomorphicHeckeAnalysis.Mz.Loc9Y
  intro hUm hWc hFix hAd hFV hSp hUnf hPer hH k _ _ k' L K _ _ hS T gc hB g n O hn
  have hCS : ConjStd := hH.2.2.2.1
  have hSC : SysCen := hH.2.2.2.2.2.1
  have hFVB : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB := fun k _ _ g N => hFV hH k g N
  obtain ⟨d, hd, c₀, κ₁, hc₀⟩ := hUnf hH k k' L K hS T gc hB g n O hn
  obtain ⟨μw, hμw, hGE⟩ := hG hAd k g (2 * n + 1)
  refine ⟨κ₁, fun κ hκ Tw hTw S hSY => ?_⟩
  obtain ⟨νH, hνH, CW, hCW⟩ := hW hUm hWc hFix hFVB hSC hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY d hd
  obtain ⟨βI, βv, κv, hβloc, hcut, hinv⟩ := hH9 hFix hSC hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY νH hνH μw hμw
  obtain ⟨ΦI, hΦ⟩ := hP hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY
  obtain ⟨c, hc⟩ := hPer hH k k' L K hS T gc hB g n O hn κ Tw hTw S hSY d hd
  obtain ⟨κG, μI, hfub⟩ := hGE (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S)
  refine ⟨c₀ * CW * κG * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, κv v,
    fun Wi => ∫ m, (βI m : ℂ) * ΦI m * conj (c (fun m' => Wi (fun w => m' w * m w))) ∂μI,
    fun i τ π φ Wi Wf hM hIs hGd hFW hIM => ?_⟩
  rw [hc₀ κ hκ Tw hTw S i τ φ hIs, hCW _ hcut i τ φ hIs hGd]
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
