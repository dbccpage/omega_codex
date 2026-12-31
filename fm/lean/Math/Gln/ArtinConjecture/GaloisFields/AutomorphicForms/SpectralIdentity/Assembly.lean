import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.Orthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.Factorisation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

theorem whittakerCoeff_smul₃ {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r) (l : ℂ) (w : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (l • w) x = l * Z.WhittakerCoefficientAt w x := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul l _

theorem infiniteComponent_one {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k N) = 1 := by
  unfold cI
  simp only [Units.val_one]
  exact Matrix.map_one _ (by show (InfinitePlace.Completion.extensionEmbedding w) 0 = 0; exact map_zero _)
    (by show (InfinitePlace.Completion.extensionEmbedding w) 1 = 1; exact map_one _)

theorem whittaker_one_eq_prod_mul_finprod {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ)
    (Wi : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (hF : WhittakerFactorsOverPlaces g φ Wi Wf) :
    (g.Z N).WhittakerCoefficientAt φ 1 = (∏ w, Wi w 1) * ∏ᶠ w : RamanujanSelberg.Pl k, Wf w 1 := by
  rw [hF 1]
  simp only [infiniteComponent_one, map_one]

theorem tensorIdentity_of_orthogonality_local_riesz_product (h1 : ArtinGalois.AutomorphicHeckeAnalysis.Mt.Orth) (h2 : Loc2) (h4 : Riesz) (h6 : ArtinGalois.AutomorphicHeckeAnalysis.Mt.Prod) : TensorFactorisationAllowingZero := by
  intro hU hP hN hA H k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₄, R4⟩ := h4 h1 h2 hU hP hN hA H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₆, R6⟩ := h6 H k k' L K hS T gc hB g n O hn
  refine ⟨max κ₄ κ₆, fun κ hκ Tw hTw S => ?_⟩
  obtain ⟨C, W0i, E₄, hR⟩ := R4 κ (le_trans (le_max_left _ _) hκ) Tw hTw S
  obtain ⟨E₆, hP6⟩ := R6 κ (le_trans (le_max_right _ _) hκ) Tw hTw S
  refine ⟨C * ∏ w, W0i w 1, E₄ ∪ E₆, fun i f Φs Φi hL ψ hψ hθ Sg hLg τ π hm => ?_⟩
  have hL4 : Large T Tw n gc g i f Φs Φi E₄ Sg := ⟨hLg.1, Finset.subset_union_left.trans hLg.2.1, hLg.2.2⟩
  have hL6 : Large T Tw n gc g i f Φs Φi E₆ Sg := ⟨hLg.1, Finset.subset_union_right.trans hLg.2.1, hLg.2.2⟩
  obtain ⟨l, φ, Wf, hI, hF, hW, hψeq, hl⟩ := hR i f Φs Φi hL ψ hψ hθ Sg hL4 τ π hm
  have hp := hP6 i f Φs Φi hL Sg hL6 τ Wf hW
  rw [hψeq, whittakerCoeff_smul₃, whittaker_one_eq_prod_mul_finprod g φ W0i Wf hF, hp]
  linear_combination (∏ w, W0i w 1) * (∏ v ∈ Sg, weightAtPlace T Tw n gc g Φs Φi τ v) * hl

theorem globalIdentity_of_unfolding_period_tensor (hU : GlobalUnfoldingIdentity) (hP : Per) (hN : Norm) (hA : Arch) (hT : TensorFactorisationAllowingZero) (hD : Unr) : GlobalIdentityAllowingZero := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, hT1⟩ := hT hU hP hN hA H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, hD1⟩ := hD H k k' L K hS T gc hB g n O hn
  refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S => ?_⟩
  obtain ⟨c₁, E₁, hc₁⟩ := hT1 κ (le_trans (le_max_left _ _) hκ) Tw hTw S
  obtain ⟨c₂, E₂, hc₂⟩ := hD1 κ (le_trans (le_max_right _ _) hκ) Tw hTw S
  refine ⟨c₁ * c₂, fun i f Φs Φi hL ψ hψ hθ τ π hm => ?_⟩
  have c2 := hL.2.1
  have c4 := hL.2.2.2.1
  have fin2 := Filter.eventually_cofinite.1 c2
  have fin4 := Filter.eventually_cofinite.1 c4
  set Sg : Finset (places k).V := (W0 T Tw n gc).S ∪ E₁ ∪ E₂ ∪ fin2.toFinset ∪ fin4.toFinset with hSg
  have hsub : (W0 T Tw n gc).S ⊆ Sg := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have hoff : ∀ v ∉ Sg, f v = 1 ∧ ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) = 1 := by
    intro v hv
    simp only [hSg, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hv
    exact ⟨hv.1.2, hv.2⟩
  have hL1 : Large T Tw n gc g i f Φs Φi E₁ Sg :=
    ⟨hsub, fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv))), hoff⟩
  have hL2 : Large T Tw n gc g i f Φs Φi E₂ Sg :=
    ⟨hsub, fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)), hoff⟩
  have e1 := hc₁ i f Φs Φi hL ψ hψ hθ Sg hL1 τ π hm
  obtain ⟨hpos, e2⟩ := hc₂ i f Φs Φi hL Sg hL2 τ π hm
  have hspl : ∏ v ∈ Sg, weightAtPlace T Tw n gc g Φs Φi τ v = (∏ v ∈ Sg \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v) *
      ∏ v ∈ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v := (Finset.prod_sdiff hsub).symm
  have hwtP : wtP (T := T) (gc := gc) g Φs τ = ∏ v ∈ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v := by
    unfold wtP
    rw [← Finset.prod_coe_sort (W0 T Tw n gc).S (weightAtPlace T Tw n gc g Φs Φi τ)]
    apply Finset.prod_congr rfl
    intro v _
    unfold weightAtPlace
    by_cases h : (places k).split v.1
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      exact (if_pos v.2).symm
  rw [hspl] at e1
  rw [hwtP]
  have hRS : ((PartialRankinSelbergResidue (base T) Sg π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  apply mul_right_cancel₀ hRS
  linear_combination ((((W0 T Tw n gc).Res π : ℝ) : ℂ)) * e1 +
    (c₁ * ∏ v ∈ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v) * e2

theorem rglob_of (h : GlobalIdentityAllowingZero) : ArtinGalois.BaseChangeLemmaOfInputs.GlobalIdentityOfResiduePositive := by
  intro hRP H k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hκ⟩ := h H k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hTw S => ?_⟩
  obtain ⟨a, ha⟩ := hκ κ hκ' Tw hTw S
  exact ⟨a, fun i f Φs Φi hL ψ hψ hθ τ π hm => ha i f Φs Φi hL ψ (fun τ => Or.inr (hψ τ)) hθ τ π hm⟩

theorem specA0 (ha : IsotypicProjectionAllowingZero) (hg : GlobalIdentityAllowingZero) (he : AtS) : SpecA := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, h1⟩ := ha H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, h2⟩ := hg H k k' L K hS T gc hB g n O hn
  obtain ⟨κ₃, h3⟩ := he H k k' L K hS T gc hB g n O hn
  refine ⟨max κ₁ (max κ₂ κ₃), fun κ hκ Tw hTw S => ?_⟩
  have k1 : κ ≥ κ₁ := le_trans (le_max_left _ _) hκ
  have k2 : κ ≥ κ₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have k3 : κ ≥ κ₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  obtain ⟨a, ha'⟩ := h2 κ k2 Tw hTw S
  refine ⟨a, fun i B hb => ?_⟩
  obtain ⟨ψ, hψ, hθ, hW⟩ := h1 κ k1 Tw hTw S i
  obtain ⟨f, Φs, Φi, c1, c2, c3, c4, c5, c6, hbp⟩ := hb
  have hL : LocData S i f Φs Φi := ⟨c1, c2, c3, c4, c5, c6⟩
  refine ⟨fun τ => (g.Z _).WhittakerCoefficientAt (ψ τ) 1, hW, fun τ π hm => ?_⟩
  rw [ha' i f Φs Φi hL ψ hψ hθ τ π hm, h3 κ k3 Tw hTw S i f Φs Φi hL B hbp τ]
  ring

theorem yId_of (hR : ResId) (hP : ResPos) (hU : MassUniq) (hA : SpecA) : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.YId := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.YId MassId'
  intro p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 k _ _ k' L K _ _ hS T gc hB g n O hn
  have H : Hyps := ⟨p1, p2, p3, p4, p5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  obtain ⟨κ₀, hκ⟩ := hA H k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hTw S => ?_⟩
  obtain ⟨a, ha⟩ := hκ κ hκ' Tw hTw S
  refine ⟨a / 2, fun i τ π B hm hb => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := ha i B hb
  obtain ⟨x, hx, h0, hd⟩ := p1 h4 h7 h8 h9 h10 h11 h12 h13 h14 k k' L K hS T gc hB n Tw hn hTw i τ π hm
  have hpos := hP H k k' L K hS T gc hB n Tw hn hTw i τ π hm
  have hr := hR h14 k k' L K hS T gc hB n Tw hn hTw i τ π hm h0
  have hA1 : AsC (W0 T Tw n gc) 1 π 0 ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hr
    exact (ne_of_gt hpos) (by exact_mod_cast hr)
  have hmass : massOf S i τ = m τ := by
    have hex : ∃ m : ArtinGalois.PW.Mem Tw i → ℂ, ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
        ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, m τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2 := ⟨m, hm1⟩
    unfold massOf
    rw [dif_pos hex]
    have := hU H k k' L K hS T gc hB n Tw hn hTw i hex.choose m (fun μ hμ => by
      rw [← hex.choose_spec μ hμ, ← hm1 μ hμ])
    rw [this]
  rw [hmass]
  have e := hm2 τ π hm
  rw [hr] at e
  apply mul_right_cancel₀ hA1
  linear_combination e / 2
end ArtinGaloisProofs.MeanTestSpectralIdentity
