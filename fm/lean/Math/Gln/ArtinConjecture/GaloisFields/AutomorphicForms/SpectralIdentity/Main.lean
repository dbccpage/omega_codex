import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.RieszRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.L9

theorem wtP_eq {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
    {i : ArtinGalois.PW.Fam Tw} (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i) :
    wtP (T := T) (gc := gc) g Φs τ = ∏ v ∈ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v := by
  unfold wtP
  rw [← Finset.prod_coe_sort (W0 T Tw n gc).S (weightAtPlace T Tw n gc g Φs Φi τ)]
  apply Finset.prod_congr rfl
  intro v _
  unfold weightAtPlace
  by_cases h : (places k).split v.1
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    exact (if_pos v.2).symm

theorem j9 : J9 := by
  intro hR hP hM hPr hAt hBv hLi hU hPer hN hTen hL9 hAR hWE hUr hRe hF hH hBU p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10 h11 h12 h13 h14
  have H : Hyps := ⟨p1, p2, p3, p4, p5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, R1⟩ := hPr H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, R2⟩ := hAt H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₃, R3⟩ := hBv h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 k k' L K hS T gc hB g n O hn
  obtain ⟨κ₄, R4⟩ := hL9 hU hPer H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₅, R5⟩ := hUr H k k' L K hS T gc hB g n O hn
  obtain ⟨hdis, hspl0⟩ := chosenPlacesDisjointSplit_holds H k k' L K hS T gc hB g n O hn
  have hCJ := conjCompletionIsoExists_holds H k k' L K hS T gc hB g n O hn
  have hv := hF H k g (2 * n + 1)
  refine ⟨max (max κ₁ κ₂) (max (max κ₃ κ₄) κ₅), fun κ hκ Tw hTw S G hSW hIs => ?_⟩
  have k1 : κ ≥ κ₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ
  have k2 : κ ≥ κ₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
  have k3 : κ ≥ κ₃ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hκ
  have k4 : κ ≥ κ₄ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hκ
  have k5 : κ ≥ κ₅ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  have hspl := hspl0 Tw hTw
  obtain ⟨C_L, hCL, hLift⟩ := hLi h4 h7 h8 h9 h10 h11 h12 h13 h14 k k' L K hS T gc hB n Tw hn hTw
  obtain ⟨hexB, C_B, hCB, hBb⟩ := R3 κ k3 Tw hTw S
  obtain ⟨cu, Cρ, hCρ, hUr5⟩ := R5 κ k5 Tw hTw S hSW
  obtain ⟨C, I, hLoc⟩ := R4 κ k4 Tw hTw S hSW
  obtain ⟨cN, hNorm⟩ := hN H k k' L K hS T gc hB g n O hn κ Tw hTw S hSW
  obtain ⟨V, hV⟩ := hTen H k k' L K hS T gc hB g n O hn κ Tw hTw S hSW
  have hAR' := hAR H k k' L K hS T gc hB g n O hn κ Tw hTw S hSW V cN C I hV hNorm hLoc
  have key : ∃ c₀ : ℂ, ∀ i (ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ), (∀ τ, IsVectorOfMember τ (ψ τ) ∧ IsKFiniteUnramifiedOff (E0 S) (ψ τ)) →
      (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) → ∀ τ (π : Form k) (ρ : ℝ), Match T gc Tw n i τ π →
      0 < PartialRankinSelbergResidue (base T) (E0 S) π →
      PartialAsaiContinuation (base T) (E0 S) 1 π 0 * (∏ v ∈ E0 S \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ v) *
        (((W0 T Tw n gc).Res π : ℝ) : ℂ) = cu * ρ * AsC (W0 T Tw n gc) 1 π 0 * (PartialRankinSelbergResidue (base T) (E0 S) π : ℂ) →
      (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * (((W0 T Tw n gc).Res π : ℝ) : ℂ) =
        c₀ * ρ * AsC (W0 T Tw n gc) 1 π 0 * wtP (T := T) (gc := gc) g (DsW S i 0).Φs τ := by
    rcases hAR' with ⟨W₀, hW₀V, hW₀⟩ | hzero
    · refine ⟨C * W₀ (fun _ => 1) * cu, fun i ψ hψ hθ τ π ρ hm hRSpos hUe => ?_⟩
      obtain ⟨Wb, hWit, hInMb⟩ := hWE H k k' L K hS T gc hB g n O hn κ Tw hTw S hSW i τ
      obtain ⟨hreal, hdec, hWz, hpet0, hclos⟩ := hV i τ
      obtain ⟨φb, hbS, hbG, hbF⟩ := hreal W₀ hW₀V Wb hInMb
      obtain ⟨hU1, hU2⟩ := hBU H k k' L K hS T gc hB g n O hn Tw hTw i τ
      have hAre := hRe H k k' L K hS T gc hB g n O hn κ Tw hTw S hSW i τ π hm
      have hRSne : ((PartialRankinSelbergResidue (base T) (E0 S) π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hRSpos)
      set A := PartialAsaiContinuation (base T) (E0 S) 1 π 0 with hA
      set RS : ℂ := ((PartialRankinSelbergResidue (base T) (E0 S) π : ℝ) : ℂ) with hRS
      have hψτ : ψ τ = (C * A / RS) • φb := by
        refine riesz_core g τ (E0 S) hv (ψ τ) φb (C * A / RS) (hψ τ).1 (hψ τ).2 hbS hbG hclos hpet0
          (fun φ => IsKFiniteUnramifiedOff (E0 S) φ ∧ ∃ W ∈ V, ∃ Wf, InMod g (E0 S) τ Wf ∧ WhittakerFactorsOverFinitePlaces g φ W Wf) ?_ ?_
        · intro φ hφ hφG
          obtain ⟨m, φs, Ws, Wfs, he, hj⟩ := hdec φ hφ hφG
          exact ⟨m, φs, he, fun j => ⟨(hj j).1, (hj j).2.1, Ws j, (hj j).2.2.1, Wfs j, (hj j).2.2.2.1, (hj j).2.2.2.2⟩⟩
        · rintro φ hφ ⟨hG, W, hWV, Wf, hIM, hFac⟩
          have e1 := orthogonality_of_finiteVolume_of_heckeOrthogonality hF hH H k k' L K hS T gc hB g n O hn κ Tw hTw S i ψ (fun τ => (hψ τ).1) hθ τ φ hφ
          have e2 := hLoc i τ π φ W Wf hm hφ hG hFac hIM
          have e3 := hW₀ W hWV
          have e4 : ∏ v ∈ E0 S, locInt g v (DsW S i 0).Φs (DsW S i 0).Φi Wf = ∏ v ∈ E0 S, localKirillovProductSameMeasure g v Wb Wf :=
            Finset.prod_congr rfl fun v hv' => t3 g τ _ _ _ Wb Wf hWit hIM v hv'
          have hTb : TrK τ φb := ⟨φb, 1, hbS, hbG.1, by funext y; simp⟩
          have hTφ : TrK τ φ := ⟨φ, 1, hφ, hG.1, by funext y; simp⟩
          have e5 := hNorm i τ π φb φ W₀ W Wb Wf hm hbS hφ hTb hTφ hbF hFac hInMb hIM
          rw [e1, e2, e4, e5, hAre, ← e3]
          field_simp
          ring
      have hprod := prod_core T Tw n gc g i (DsW S i 0).Φs (DsW S i 0).Φi τ (E0 S) Wb hWit hdis hspl hCJ hU1 hU2
      have hspl2 : ∏ v ∈ E0 S, weightAtPlace T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ v =
          (∏ v ∈ E0 S \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ v) *
          ∏ v ∈ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ v :=
        (Finset.prod_sdiff (badPlaces_subset_exceptionalPlaces S hSW)).symm
      rw [hψτ, whittakerCoeff_smul₃, whittaker_one_eq_arch_mul_finprod g φb W₀ Wb hbF, hprod, hspl2, ← wtP_eq T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ]
      set P' := ∏ v ∈ E0 S \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ v with hP'
      set Wp := wtP (T := T) (gc := gc) g (DsW S i 0).Φs τ with hWp
      set W1 := W₀ (fun _ => 1) with hW1
      set Rs : ℂ := (((W0 T Tw n gc).Res π : ℝ) : ℂ) with hRs
      have hl : C * A / RS * RS = C * A := div_mul_cancel₀ _ hRSne
      apply mul_right_cancel₀ hRSne
      linear_combination (W1 * (P' * Wp) * Rs) * hl + (C * W1 * Wp) * hUe
    · refine ⟨0, fun i ψ hψ hθ τ π ρ hm hRSpos hUe => ?_⟩
      obtain ⟨hreal, hdec, hWz, hpet0, hclos⟩ := hV i τ
      have hψτ : ψ τ = (0 : ℂ) • ψ τ := by
        refine riesz_core g τ (E0 S) hv (ψ τ) (ψ τ) 0 (hψ τ).1 (hψ τ).2 (hψ τ).1 (hψ τ).2 hclos hpet0
          (fun φ => IsKFiniteUnramifiedOff (E0 S) φ) ?_ ?_
        · intro φ hφ hφG
          obtain ⟨m, φs, Ws, Wfs, he, hj⟩ := hdec φ hφ hφG
          exact ⟨m, φs, he, fun j => ⟨(hj j).1, (hj j).2.1⟩⟩
        · intro φ hφ hG
          rw [orthogonality_of_finiteVolume_of_heckeOrthogonality hF hH H k k' L K hS T gc hB g n O hn κ Tw hTw S i ψ (fun τ => (hψ τ).1) hθ τ φ hφ, hzero i τ φ hφ hG,
            zero_mul]
      rw [hψτ, whittakerCoeff_smul₃]
      ring
  obtain ⟨c₀, hkey⟩ := key
  refine ⟨c₀ / 2, max C_L (C_B * Cρ), lt_of_lt_of_le hCL (le_max_left _ _), fun i τ => ?_⟩
  obtain ⟨ψ, hψ, hθ, hWc⟩ := R1 κ k1 Tw hTw S hSW i
  obtain ⟨π, hm, hcond⟩ := hLift i τ
  obtain ⟨B, hIsB⟩ := hexB i
  obtain ⟨hB1, hB2⟩ := hBb i B hIsB
  have hwt := R2 κ k2 Tw hTw S hSW i B hIsB τ
  obtain ⟨ρ, hρ1, hρ2, hRSpos, hUe⟩ := hUr5 i τ π hm
  obtain ⟨x, hx, h0, hd⟩ := p1 h4 h7 h8 h9 h10 h11 h12 h13 h14 k k' L K hS T gc hB n Tw hn hTw i τ π hm
  have hpos := hP H k k' L K hS T gc hB n Tw hn hTw i τ π hm
  have hr := hR h14 k k' L K hS T gc hB n Tw hn hTw i τ π hm h0
  have hA1 : AsC (W0 T Tw n gc) 1 π 0 ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hr
    exact (ne_of_gt hpos) (by exact_mod_cast hr)
  have hMU := hM H k k' L K hS T gc hB n Tw hn hTw i (G.m i) (fun τ => (g.Z _).WhittakerCoefficientAt (ψ τ) 1) (fun μ hμ => by
    rw [← hIs i μ hμ, hWc μ hμ])
  have hk := hkey i ψ hψ hθ τ π ρ hm hRSpos hUe
  rw [hwt, hr, hd] at hk
  have ht : 0 ≤ (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ)) :=
    Real.rpow_nonneg (T_nonneg Tw i.1) _
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (inv_nonneg.2 hCB.le) ht) hB1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 hCρ) hρ1
  have hCm : C_B * Cρ ≤ max C_L (C_B * Cρ) := le_max_right _ _
  have hCBρ : 0 < C_B * Cρ := mul_pos hCB hCρ
  refine ⟨π, ρ * B, x, hm.1, le_trans hcond (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (T_nonneg Tw i.1) _)), hm.2,
    ?_, ?_, hx, h0, hd, ?_⟩
  · calc (max C_L (C_B * Cρ))⁻¹ * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ))
        ≤ (C_B * Cρ)⁻¹ * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hCBρ hCm) ht
      _ = Cρ⁻¹ * (C_B⁻¹ * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ))) := by
          rw [mul_inv]; ring
      _ ≤ Cρ⁻¹ * B := mul_le_mul_of_nonneg_left hB1 (inv_nonneg.2 hCρ.le)
      _ ≤ ρ * B := mul_le_mul_of_nonneg_right hρ1 hB0
  · calc ρ * B ≤ Cρ * B := mul_le_mul_of_nonneg_right hρ2 hB0
      _ ≤ Cρ * (C_B * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hB2 hCρ.le
      _ = (C_B * Cρ) * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ)) := by ring
      _ ≤ max C_L (C_B * Cρ) * (W0 T Tw n gc).T i ^ (-((W0 T Tw n gc).N * ((W0 T Tw n gc).N - 1) / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCm ht
  · rw [congrFun hMU τ]
    apply mul_right_cancel₀ hA1
    push_cast
    linear_combination hk / 2
end ArtinGaloisProofs.MeanTestSpectralIdentity
