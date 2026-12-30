import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.DeepAndFixedPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

def LocalTestsAtS : Prop := In → Tree → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc →
  ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n →
  ∃ O₀ : ℕ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ Lf : LocFam Tw n g, LocalFamilyAtSplitPlaces T Tw n gc g O₀ Lf

theorem localTestsAtS_of_localTestFunctions (hM : MemberLocalComponents) (hSd : LocTestSdP2) (hD4 : DeepS4) (hSf : LocalTestFunctionFinitePlaces) (hBr : AdelicBoundsOfSplitLocalBounds) (hC : AdelicConjugationCompatible) :
    LocalTestsAtS := by
  intro hIn hSubgroupTreeOfCharts hLoc hE1 hMS hNP hOne hSL hEP hST hSCF k _ _ k' L K _ _ hS T gc hB g n hn
  obtain ⟨O, hO⟩ := hSd hLoc hE1 hD4 (2 * n) (odd_two_mul_add_one n)
  refine ⟨O, fun Tw hN => ?_⟩
  have key : ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S → ∃ Cv Φv, KeyS T Tw n gc g O v h Cv Φv := by
    intro v h hv
    obtain ⟨M, τ0, hτ0, hfam⟩ := hM hIn hSubgroupTreeOfCharts hMS hNP hOne hSL hE1 hEP hST hSCF k k' L K hS T gc hB g n hn Tw hN v h hv
    by_cases hd : v.1 ∈ Tw.Sd
    · exact keyS_deep hBr hC hB g hO v h hv hd (fun i => by
        obtain ⟨σ₁, σ₂, hLc, hg1, hg2, hDi, hDu, hω, ht, hEll, -⟩ := hfam i
        exact ⟨σ₁, σ₂, hLc, hg1, hg2, hDi, hDu, hω, ht, hEll hd⟩)
    · exact keyS_fix hBr hC hSf hLoc hB g O v h hv hd τ0 hτ0 (fun i => by
        obtain ⟨σ₁, σ₂, hLc, hg1, hg2, hDi, hDu, hω, ht, -, hfx⟩ := hfam i
        obtain ⟨-, j, χ, hχ, h1, h2⟩ := hfx hd
        exact ⟨σ₁, σ₂, hLc, hDu, hω, ht, j, χ, hχ, h1, h2⟩)
  choose Cv Φv hK using key
  let Lf : LocFam Tw n g := ⟨fun i μ v h => if hv : v ∈ (W0 T Tw n gc).S then Φv v h hv i else fun _ => 0,
    fun _ _ _ _ _ => 0⟩
  have hloc : ∀ i μ v (hv : IsSplitPlaceOfS T Tw n gc v),
      Lf.loc i μ v = fun s => Φv v hv.2 hv.1 i (cpt (g.Qs v hv.2).w s).val := by
    intro i μ v hv
    funext s
    simp [LocFam.loc, Lf, hv.2, hv.1]
  let Cv' : (places k).V → ℝ := fun v =>
    if h : (places k).split v ∧ v ∈ (W0 T Tw n gc).S then Cv v h.1 h.2 else 0
  have hnn : ∀ w, 0 ≤ Cv' w := by
    intro w
    simp only [Cv']
    split_ifs with hw
    · exact (hK w hw.1 hw.2).1
    · exact le_rfl
  have hCv' : ∀ v (hv : IsSplitPlaceOfS T Tw n gc v), Cv' v = Cv v hv.2 hv.1 := by
    intro v hv
    simp only [Cv', dif_pos (And.intro hv.2 hv.1)]
  obtain ⟨Ctot, hCle⟩ : ∃ Ctot : ℝ, ∀ v (hv : IsSplitPlaceOfS T Tw n gc v), Cv v hv.2 hv.1 ≤ Ctot :=
    ⟨∑ x ∈ (W0 T Tw n gc).S, Cv' x, fun v hv => by
      have := Finset.single_le_sum (f := Cv') (fun w _ => hnn w) hv.1
      rwa [hCv' v hv] at this⟩
  refine ⟨Lf, fun i μ v h hv => ?_, fun i μ μ' v h hv => by simp [Lf, hv], ⟨Ctot, fun i μ v hv => ?_⟩,
    fun R => ⟨⌈Ctot⌉₊, fun i v hv r hr hrn => ?_⟩, ⟨Ctot, fun i v hv hd s hs hne => ?_⟩⟩
  · have e : Lf.Φs i μ v h = Φv v h hv i := by simp [Lf, hv]
    rw [e]
    exact splitLocalCondition_congr hv ((hK v h hv).2 i).1
  · obtain ⟨B, a, y, hPB, hdp, hfx⟩ := ((hK v hv.2 hv.1).2 i).2.1
    refine ⟨B, a, y, by rw [hloc i μ v hv]; exact hPB, fun hd => ?_, fun hd => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hdp hd
      exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right (hCle v hv) (by positivity)), by linarith [hCle v hv],
        fun r => le_trans (h3 r) (mul_le_mul_of_nonneg_right (hCle v hv) (by positivity))⟩
    · obtain ⟨h1, h2, h3⟩ := hfx hd
      exact ⟨le_trans h1 (hCle v hv), le_trans h2 (hCle v hv), fun r => le_trans (h3 r) (hCle v hv)⟩
  · rw [hloc i 0 v hv]
    have hc := ((hK v hv.2 hv.1).2 i).2.2.1 r hrn
    refine cornerInv_mono ?_ hc
    split_ifs
    · exact Nat.add_le_add_left (Nat.ceil_mono (hCle v hv)) _
    · exact Nat.ceil_mono (hCle v hv)
  · rw [hloc i 0 v hv] at hne
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ((hK v hv.2 hv.1).2 i).2.2.2 hd s hs hne
    refine ⟨z, hz1, hz2, hz3, fun w hw a' b' => le_trans (hz4 w hw a' b') ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast q_ge_one v) (by linarith [hCle v hv])

end ArtinGaloisProofs.TestSystemExistence
