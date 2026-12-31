import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.SupportBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.UnramifiedPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.RamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.Normalisation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ArchimedeanPiece
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx
variable {k : Fld} [NumberField k] [IsCMField k]

theorem arch_smul {N : ℕ} {l : (k →+* ℂ) → Multiset ℤ} {κ : ℕ} {Φa : RamanujanSelberg.G k N → ℂ} (h : Arch l κ Φa) (c : ℂ) :
    Arch l κ (c • Φa) := by
  obtain ⟨x, Φ, v, h1, h2⟩ := h
  exact ⟨c * x, Φ, v, fun s => by simp [h1 s, mul_assoc], h2⟩

section merge
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}

def merge (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (L₁ L₂ : LocFam Tw n g) : LocFam Tw n g :=
  ⟨fun i μ v h => if IsSplitPlaceOfS T Tw n gc v then L₁.Φs i μ v h else L₂.Φs i μ v h, L₂.Φi⟩

theorem merge_loc_in (L₁ L₂ : LocFam Tw n g) {v} (hv : IsSplitPlaceOfS T Tw n gc v) (i μ) :
    (merge T gc L₁ L₂).loc i μ v = L₁.loc i μ v := by
  funext s; simp [LocFam.loc, merge, hv, hv.2]

theorem merge_loc_out (L₁ L₂ : LocFam Tw n g) {v} (hv : ¬ IsSplitPlaceOfS T Tw n gc v) (i μ) :
    (merge T gc L₁ L₂).loc i μ v = L₂.loc i μ v := by
  funext s; unfold LocFam.loc merge; split_ifs <;> simp_all

theorem localFamilyAtSplitPlaces_merge {O₁ : ℕ} {L₁ : LocFam Tw n g} (L₂ : LocFam Tw n g) (h : LocalFamilyAtSplitPlaces T Tw n gc g O₁ L₁) :
    LocalFamilyAtSplitPlaces T Tw n gc g O₁ (merge T gc L₁ L₂) where
  cl i μ v hv hS := by
    have : IsSplitPlaceOfS T Tw n gc v := ⟨hS, hv⟩
    simpa [merge, this] using h.cl i μ v hv hS
  indep i μ μ' v hv hS := by
    have : IsSplitPlaceOfS T Tw n gc v := ⟨hS, hv⟩
    simpa [merge, this] using h.indep i μ μ' v hv hS
  bd := by
    obtain ⟨C, hC⟩ := h.bd
    exact ⟨C, fun i μ v hv => by rw [merge_loc_in L₁ L₂ hv]; exact hC i μ v hv⟩
  corner R := by
    obtain ⟨C, hC⟩ := h.corner R
    exact ⟨C, fun i v hv r hr hrn => by rw [merge_loc_in L₁ L₂ hv]; exact hC i v hv r hr hrn⟩
  shape := by
    obtain ⟨C, hC⟩ := h.shape
    exact ⟨C, fun i v hv hd s hs hne => by rw [merge_loc_in L₁ L₂ hv] at hne; exact hC i v hv hd s hs hne⟩

theorem localFamilyTranslationBounds_merge {O₂ : ℕ} (L₁ : LocFam Tw n g) {L₂ : LocFam Tw n g} {C : ℝ} {R : Finset (places k).V}
    {t : RamanujanSelberg.G k (2 * n + 1)} (h : LocalFamilyTranslationBounds T Tw n gc g O₂ L₂ C R t) : LocalFamilyTranslationBounds T Tw n gc g O₂ (merge T gc L₁ L₂) C R t := by
  obtain ⟨ht1, ht2, hD, hB, hoff, hstd, hm⟩ := h
  refine ⟨ht1, ht2, hD, hB, hoff, fun i v hv => ?_, fun i μ hμ v hv => ?_⟩
  · rw [merge_loc_out L₁ L₂ hv i 0]; exact hstd i v hv
  · rw [merge_loc_out L₁ L₂ hv i μ, merge_loc_out L₁ L₂ hv i 0]; exact hm i μ hμ v hv

theorem localFamilyOffSplitPlaces_merge {O₂ : ℕ} (L₁ : LocFam Tw n g) {L₂ : LocFam Tw n g} (h : LocalFamilyOffSplitPlaces T Tw n gc g O₂ L₂) :
    LocalFamilyOffSplitPlaces T Tw n gc g O₂ (merge T gc L₁ L₂) where
  clS i μ hμ v hv hS := by
    have : ¬ IsSplitPlaceOfS T Tw n gc v := fun h' => hS h'.1
    simpa [merge, this] using h.clS i μ hμ v hv hS
  clI i μ hμ v hv := h.clI i μ hμ v hv
  main := by
    obtain ⟨C, R, t, hmb⟩ := h.main
    exact ⟨C, R, t, localFamilyTranslationBounds_merge L₁ hmb⟩

end merge

theorem pure_of_pureTensorData {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {i : ArtinGalois.PW.Fam Tw}
    {f : ∀ v : (places k).V, ArtinGalois.AW.grp n ((places k).split v) → ℂ} {Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    {Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ}
    {Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsUniformPureDatum T Tw n gc g i f Φ Φs Φi) : Pure T Tw n gc g i f Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Φs, Φi, h1, h2, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨ω, E, a, -, b, c⟩ := h3 v hv
    exact ⟨ω, E, a, b, c⟩
  · obtain ⟨ω, E, a, -, b⟩ := h4 v hv
    exact ⟨ω, E, a, b⟩

theorem unr_r {g : GlobalChoices k} (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (h : (g.Z 0).Unr Sg) : (g.Z r).Unr Sg := by
  have e : (g.Z r).ψ = (g.Z 0).ψ := (g.hψ.1 r).trans (g.hψ.1 0).symm
  unfold Fix.Unr at h ⊢
  rw [e]; exact h

set_option maxHeartbeats 2000000 in
theorem assembleZ : ArtinGalois.AutomorphicHeckeAnalysis.Sx.SystemExistenceOfNormalisation := by
  intro hOS3 hOI3 hBPS hBPI hPsi hPU hCI hBS hBOI hyp98 hSd2 hD4 hSf2 hM2 hGF hCS hUni hPL hSL hNP hOne hWU hWS hMS
    hEP hST hSCF hSch hIn hSubgroupTreeOfCharts hSat hLoc hE1 hAs
  have hC : AdelicConjugationCompatible := testSystem_comparison_piece hCS
  have hLS := localTestsAtS_of_localTestFunctions hM2 hSd2 hD4 hSf2 hBS hC
  have hLOQ := outsideLocalTestsPsiNormalised_of_split_inert (splitLocalTestsPsiNormalised_of_comparison hOS3 hyp98 hC hCI) (inertLocalTestsPsiNormalised_of_local hOI3 hBOI hC hCI) hPU
  have hGN : GNormP := gNormP hGF hCI
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.SysEx5 ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g n hn
  obtain ⟨κ₀, hκ⟩ := testSystem_archimedean_piece hLoc.inf k g n (hPsi k hB g) hn
  obtain ⟨O₁, h1⟩ := hLS hIn hSubgroupTreeOfCharts hLoc hE1 hMS hNP hOne hSL hEP hST hSCF k k' L K hS T gc hB g n hn
  obtain ⟨O₂, h2⟩ := hLOQ hIn hSubgroupTreeOfCharts hSat hLoc hE1 hAs hWU hWS hMS hNP hOne hSL k k' L K hS T gc hB g n hn
  obtain ⟨O, hOsz⟩ := gSizeP hC k k' L K hS T gc hB g n O₁ O₂ hn
  obtain ⟨S₀, hS₀⟩ := (hPL k 0 (g.Z 0)).2
  refine ⟨O, κ₀, fun κ Tw hN h0 hg => ?_⟩
  obtain ⟨L₁, hL₁⟩ := h1 Tw hN
  obtain ⟨L₂, hclS, hclI, C, R, t, hMB, hPA⟩ := h2 Tw hN
  have hok : IsGoodLocalFamily T Tw n gc g O₁ O₂ (merge T gc L₁ L₂) :=
    ⟨localFamilyAtSplitPlaces_merge L₂ hL₁, localFamilyOffSplitPlaces_merge L₁ ⟨hclS, hclI, ⟨C, R, t, hMB⟩⟩⟩
  have hMBm := localFamilyTranslationBounds_merge (gc := gc) L₁ hMB
  obtain ⟨Φa, har, haw⟩ := hκ κ Tw hN h0 hg
  obtain ⟨c, hc⟩ := hGN hC hPsi k k' L K hS T gc hB g n O₁ O₂ Tw _ κ Φa hn hN hok har haw
  obtain ⟨Csz, hsz⟩ := hOsz Tw _ hN hok
  let S : Sys T Tw n gc g κ O :=
    { Φa := c • Φa
      Φf := (merge T gc L₁ L₂).Φf
      arch := arch_smul har c
      pure := fun i μ hμ => ⟨fOf T Tw n gc i μ, fOf_mono T Tw n gc i μ, fOf_cof T Tw n gc i μ,
        pure_of_pureTensorData (pureTensorData_of_localFamily hok i μ hμ)⟩
      size := ⟨Csz, hsz⟩
      levelBound₂ := gLevrP hC k k' L K hS T gc hB g n O₁ O₂ Tw _ hn hN hok
      hk := productOfLocalHeckeIdentities_holds hC k k' L K hS T gc hB g n O₁ O₂ Tw _ hn hN hok
      norm := hc }
  refine ⟨S, ?_, ?_⟩
  · obtain ⟨L₀, hL₀, hsv⟩ := norm_entry_le_of_support hok
    exact ⟨L₀, hL₀, hsv⟩
  · obtain ⟨ht1, ht2, hD, hBar, hoff, hstd, hm⟩ := hMBm
    let E₀ : Finset (places k).V := ((W0 T Tw n gc).S : Finset (places k).V) ∪ R ∪ S₀.image rep
    refine ⟨(E₀, t), fun v hv => ?_, hBar, ht2, hD, fun v hv' => ?_, fun r => ?_, fun i μ hμ => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    · rcases hv' with hv' | hv'
      · have hvR : v ∉ R := fun h => hv' (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        exact ⟨hoff v hvR v.1 (mem_above.mpr (Or.inl rfl)), hoff v hvR _ (mem_above.mpr (Or.inr rfl))⟩
      · have h1' : v.1 ∈ Tw.S := (Finset.mem_subtype (p := Chosen)).mp hv'
        exact ⟨ht1 _ h1', ht1 _ ((ArtinGaloisProofs.g1true.conjOf_mem_iff Tw v.1).mpr h1')⟩
    · apply unr_r r
      apply hS₀
      intro w hw
      have hwr := mem_above_rep w
      have hrE : rep w ∈ E₀ := Finset.mem_union_right _ (Finset.mem_image_of_mem rep hw)
      rcases mem_above.mp hwr with e | e
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rep w, hrE, e.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rep w, hrE, e.symm⟩)
    · refine ⟨⟨(merge T gc L₁ L₂).Φs i μ, (merge T gc L₁ L₂).Φi i μ⟩, ⟨fOf T Tw n gc i μ, fOf_mono T Tw n gc i μ,
        fun v hv => fOf_one T Tw n gc i μ v hv, pureTensorData_of_localFamily hok i μ hμ, fun v => ?_, fun v hvS hv => ?_⟩,
        fun v hvS w hw a b hab => ?_⟩
      · by_cases hI : IsSplitPlaceOfS T Tw n gc v
        · obtain ⟨CS, hbS⟩ := hok.1.bd
          obtain ⟨B, a, y, hPB, -, -⟩ := hbS i μ v hI
          exact ⟨B, fun s hs => hPB.1 s hs⟩
        · obtain ⟨B, a, y, hPB, -⟩ := (hm i μ hμ v hI).1
          exact ⟨B, fun s hs => hPB.1 s hs⟩
      · have hnot : ¬ IsSplitPlaceOfS T Tw n gc v := fun h' => hvS h'.1
        have hlen : lenAt μ v = 1 := lenAt_eq_one (fun h' => by
          obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp h'
          exact hv p hp hpv)
        have heq : (merge T gc L₁ L₂).loc i μ v = (merge T gc L₁ L₂).loc i 0 v := (hm i μ hμ v hnot).2.2.1 hlen
        obtain ⟨c', hc0, hcR, hst⟩ := hstd i v hnot
        refine ⟨c', hc0, fun hvE => hcR (fun h' => hvE (Finset.mem_union_left _ (Finset.mem_union_right _ h'))),
          fun s hs => ?_⟩
        have := hst s hs
        show (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → (merge T gc L₁ L₂).loc i μ v (g.act s t⁻¹) = c') ∧
          ((merge T gc L₁ L₂).loc i μ v (g.act s t⁻¹) ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
            cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
            cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)
        rw [heq]; exact this
      · by_cases hsp : (places k).split v
        · exact hBPS hC hCI k hB g n v hsp t hD hBar ((hPA v hvS).1 hsp) w hw a b hab
        · exact hBPI hC hCI k hB g n v hsp t ((hPA v hvS).2 hsp) w hw a b hab

end ArtinGaloisProofs.TestSystemExistence
