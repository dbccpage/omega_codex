import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertWeight
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.inertWeight_asaiFactor_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.InertWeightOfPieces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.InertWeightOfPieces ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.WtIn
  intro I1 I2 I3 I4 LB h1 h2 h3 h4 h5 h6 h7 h8 k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, H1⟩ := I1 h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, H2⟩ := I2 h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T gc hB g n O hn
  obtain ⟨κ3, H3⟩ := I3 h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T gc hB g n O hn
  obtain ⟨κ4, H4⟩ := I4 h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T gc hB g n O hn
  refine ⟨max (max κ1 κ2) (max κ3 κ4), fun κ hκ Tw hN S hSY => ?_⟩
  have hk1 : κ ≥ κ1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ
  have hk2 : κ ≥ κ2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
  have hk3 : κ ≥ κ3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have hk4 : κ ≥ κ4 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  obtain ⟨C, hC, hCb⟩ := LB h3 k k' L K hS T gc hB n Tw hN
  have G1 := H1 κ hk1 Tw hN S hSY
  have G2 := H2 κ hk2 Tw hN S hSY
  have G3 := H3 κ hk3 Tw hN S hSY
  have G4 := H4 κ hk4 Tw hN S hSY
  choose c1 hc1 using G1
  choose c2 hc2 using G2
  choose c3 hc3p hc3 using G3
  refine ⟨fun v => if hv : v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S then
      (if h : ¬ (places k).split v then c1 v hv h * conj (c2 v hv h) / ((c3 v hv h : ℝ) : ℂ) else 0) else 0,
    C, hC, fun i τ π hM v hv hsp => ?_⟩
  have hvS : v ∉ (W0 T Tw n gc).S := (Finset.mem_sdiff.mp hv).2
  obtain ⟨⟨r, hr1, hr2, hr⟩, hL1, hL2⟩ := (hCb i τ π hM v hvS)
  have hCi : 0 < C⁻¹ := inv_pos.mpr hC
  have hLpos : 0 < ‖localRankinSelbergLAtOne (base T) v π‖ := lt_of_lt_of_le hCi hL1
  refine ⟨‖localRankinSelbergLAtOne (base T) v π‖⁻¹, ?_, ?_, ?_⟩
  · rw [inv_le_inv₀ hC hLpos]; exact hL2
  · rw [inv_le_comm₀ hLpos hC]; exact hL1
  · obtain ⟨⟨φ0, σ0, hM0, hL0⟩, hW⟩ := G4 v hv hsp i τ π hM
    obtain ⟨W0', hW0⟩ := hW φ0 σ0 hM0 hL0
    have hk0 := hc3 v hv hsp i τ π hM φ0 σ0 hM0 hL0 W0' hW0
    have hkne : (g.Qi v hsp).kirillovProduct₂ W0' W0' ≠ 0 := by
      rw [hk0]; exact_mod_cast (mul_pos (hc3p v hv hsp) hLpos).ne'
    have hex : ∃ b : ℂ, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v hsp).x (2 * n + 1)), IsFormOfMember τ φ ∧
        ArtinGalois.Aut.Loc (g.Qi v hsp).w φ σ ∧
        (g.Qi v hsp).IsInertWhittakerValue (nμ (g.Qi v hsp) (2 * n)) ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v hsp) σ b :=
      ⟨c1 v hv hsp * conj ((g.Qi v hsp).per W0') / (g.Qi v hsp).kirillovProduct₂ W0' W0', φ0, σ0, hM0, hL0,
        (hc1 v hv hsp i τ π hM φ0 σ0 hM0 hL0 W0' hW0 _).mpr (by field_simp)⟩
    have hw : weightAtPlace T Tw n gc g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ v = hex.choose := by
      unfold weightAtPlace wtI
      rw [dif_neg hsp, if_neg hvS, dif_pos hex]
    rw [hw]
    beta_reduce
    rw [dif_pos hv, dif_pos hsp]
    obtain ⟨φ1, σ1, hM1, hL1', hB1⟩ := hex.choose_spec
    obtain ⟨W1, hW1⟩ := hW φ1 σ1 hM1 hL1'
    have e1 := (hc1 v hv hsp i τ π hM φ1 σ1 hM1 hL1' W1 hW1 _).mp hB1
    rw [hc2 v hv hsp i τ π hM φ1 σ1 hM1 hL1' W1 hW1, hc3 v hv hsp i τ π hM φ1 σ1 hM1 hL1' W1 hW1, hr] at e1
    rw [hr]
    have hc3ne : ((c3 v hv hsp : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hc3p v hv hsp).ne'
    have hLne : ((‖localRankinSelbergLAtOne (base T) v π‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
    rw [map_mul, Complex.conj_ofReal] at e1
    push_cast at e1 ⊢
    field_simp
    linear_combination e1
