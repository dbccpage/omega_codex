import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.LocalWeights
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.RankinSelbergFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights

theorem inv_le_mul_and_mul_le {a b A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : A⁻¹ ≤ a ∧ a ≤ A) (hb : B⁻¹ ≤ b ∧ b ≤ B) :
    (A * B)⁻¹ ≤ a * b ∧ a * b ≤ A * B := by
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hA) ha.1
  have hb0 : 0 < b := lt_of_lt_of_le (inv_pos.mpr hB) hb.1
  refine ⟨?_, mul_le_mul ha.2 hb.2 hb0.le hA.le⟩
  rw [mul_inv]
  exact mul_le_mul ha.1 hb.1 (inv_pos.mpr hB).le ha0.le

theorem inv_le_inv_and_inv_le {a A : ℝ} (hA : 0 < A) (ha : A⁻¹ ≤ a ∧ a ≤ A) : A⁻¹ ≤ a⁻¹ ∧ a⁻¹ ≤ A := by
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hA) ha.1
  refine ⟨inv_anti₀ ha0 ha.2, ?_⟩
  have := inv_anti₀ (inv_pos.mpr hA) ha.1
  rwa [inv_inv] at this

theorem inv_le_and_le_of_le {a A M : ℝ} (hA : 0 < A) (hAM : A ≤ M) (ha : A⁻¹ ≤ a ∧ a ≤ A) : M⁻¹ ≤ a ∧ a ≤ M :=
  ⟨le_trans (inv_anti₀ hA hAM) ha.1, le_trans ha.2 hAM⟩

theorem xu2_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.LocalWeightOfSplitInert := by
  intro hL hSp hIn hA4 hL1 hPl hE hSpT hSU hSp2 hH
  have hSp' := hSp hA4 hL1 hPl hE hSpT hSU hSp2 hH
  have hIn' := hIn hA4 hL1 hPl hE hSpT hSU hSp2 hH
  have hL' := hL hPl
  unfold ForallGlobalChoices ForallTwistData at *
  intro k i1 i2 k' L K i3 i4 hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := hSp' k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := hIn' k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S hSY => ?_⟩
  obtain ⟨as, Cs, hCs, hs⟩ := h1 κ (le_trans (le_max_left _ _) hκ) Tw hN S hSY
  obtain ⟨ai, Ci, hCi, hi⟩ := h2 κ (le_trans (le_max_right _ _) hκ) Tw hN S hSY
  obtain ⟨CL, hCL, hl⟩ := hL' k k' L K hS T gc hB n Tw hN
  refine ⟨fun v => if (places k).split v then as v else ai v, max (Cs * (CL * CL)) (Ci * CL),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun i τ π hm v hv => ?_⟩
  have hvS : v ∉ (W0 T Tw n gc).S := (Finset.mem_sdiff.mp hv).2
  obtain ⟨⟨r, hr1, hr2, hre⟩, hl1, hl2⟩ := hl i τ π hm v hvS
  have hr0 : 0 < r := lt_of_lt_of_le (inv_pos.mpr hCL) hr1
  by_cases hsp : (places k).split v
  · obtain ⟨ρ', h1', h2', hw⟩ := hs i τ v hv hsp
    have hb1 := inv_le_mul_and_mul_le hCs hCL ⟨h1', h2'⟩ ⟨hl1, hl2⟩
    have hb2 := inv_le_mul_and_mul_le (mul_pos hCs hCL) hCL hb1 (inv_le_inv_and_inv_le hCL ⟨hr1, hr2⟩)
    have hM : Cs * CL * CL ≤ max (Cs * (CL * CL)) (Ci * CL) := by rw [mul_assoc]; exact le_max_left _ _
    have hb3 := inv_le_and_le_of_le (by positivity) hM hb2
    refine ⟨ρ' * ‖localRankinSelbergLAtOne (base T) v π‖ * r⁻¹, hb3.1, hb3.2, ?_⟩
    rw [hw, hre]
    simp only [if_pos hsp]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
    try ring
  · obtain ⟨ρ', h1', h2', hw⟩ := hi i τ π hm v hv hsp
    have hb1 := inv_le_mul_and_mul_le hCi hCL ⟨h1', h2'⟩ ⟨hl1, hl2⟩
    have hb3 := inv_le_and_le_of_le (M := max (Cs * (CL * CL)) (Ci * CL)) (by positivity) (le_max_right _ _) hb1
    refine ⟨ρ' * ‖localRankinSelbergLAtOne (base T) v π‖, hb3.1, hb3.2, ?_⟩
    rw [hw]
    simp only [if_neg hsp]
    push_cast
    ring

theorem kirillovWitnessesOfPlancherel_of_weights (hW : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.KirillovWitnessesOfInputs) (hL : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.LBd) (hSp : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.SplitLocalWeightFormula) (hIn : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.WtIn) :
    ArtinGalois.ConditionalImplications.KirillovWitnessesOfPlancherel :=
  head_of hW (xu2_holds hL hSp hIn)

end ArtinGaloisProofs.MeanTestUnramified
