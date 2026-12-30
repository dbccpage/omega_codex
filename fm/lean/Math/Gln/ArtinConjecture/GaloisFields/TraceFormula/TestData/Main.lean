import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestData.Level
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TestDataBounded
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.TestFunctionNeighbourhoods
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem unitary_character_of_bounded {K : Type} [Field K] (ω : Kˣ →* ℂˣ) (c : ℂ) (hc : c ≠ 0) (B : ℝ)
    (h : ∀ z : Kˣ, ‖(ω z : ℂ) * c‖ ≤ B) : IsUnitaryCharacter₂ ω := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have bnd : ∀ (z : Kˣ) (n : ℕ), ‖((ω z : ℂˣ) : ℂ)‖ ^ n ≤ B / ‖c‖ := by
    intro z n
    rw [le_div_iff₀ hc']
    have := h (z ^ n)
    rwa [map_pow, Units.val_pow_eq_pow_val, norm_mul, norm_pow] at this
  have key : ∀ z : Kˣ, ¬ 1 < ‖((ω z : ℂˣ) : ℂ)‖ := by
    intro z hz
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / ‖c‖) hz
    exact absurd (bnd z n) (not_le.2 hn)
  intro z
  have h1 := key z
  have h2 := key z⁻¹
  have hpos : 0 < ‖((ω z : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  rw [not_lt] at h1 h2
  have : 1 ≤ ‖((ω z : ℂˣ) : ℂ)‖ := by
    by_contra hlt; push_neg at hlt
    exact absurd h2 (not_le.2 (one_lt_inv₀ hpos |>.2 hlt))
  linarith

theorem choose_eps {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r N : ℕ}
    (O : Set (Matrix (Fin r) (Fin r) K)) (hO : O ∈ 𝓝 1) (W : Set (Matrix (Fin N) (Fin N) K)) (hW : W ∈ 𝓝 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ EntrywiseBallAtOne r ε ⊆ O ∧ ∀ p ∈ EntrywiseBallAtOne r ε, upperLeftCornerMatrix N p ∈ W := by
  have hU : O ∩ (fun p : Matrix (Fin r) (Fin r) K => upperLeftCornerMatrix N p) ⁻¹' W ∈ 𝓝 1 :=
    Filter.inter_mem hO (continuous_upperLeftCornerMatrix.continuousAt.preimage_mem_nhds (by rw [upperLeftCornerMatrix_one]; exact hW))
  obtain ⟨ε₀, hε₀, hsub⟩ := exists_entrywiseBallAtOne_subset hU
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, ?_⟩
  · intro p hp; exact (hsub fun i j => (hp i j).trans (min_le_left _ _)).1
  · intro p hp; exact (hsub fun i j => (hp i j).trans (min_le_left _ _)).2

section q
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem omegaS {G : Glob F k} (Q : QS G) {N : ℕ} (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (ω : Q.x.Kˣ →* ℂˣ)
    (hT : Q.Test ω Φ) (hB : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B) : ∃ ω' : Q.x.Kˣ →* ℂˣ, Q.Test ω' Φ ∧ IsUnitaryCharacter₂ ω' := by
  obtain ⟨B, hB⟩ := hB
  by_cases h0 : ∃ s, Φ s ≠ 0
  · obtain ⟨s, hs⟩ := h0
    exact ⟨ω, hT, unitary_character_of_bounded ω (Φ s) hs B fun z => by rw [← hT.2.2 z s]; exact hB _⟩
  · push_neg at h0
    refine ⟨1, ⟨hT.1, hT.2.1, fun z s => by simp [h0]⟩, fun z => by simp⟩

theorem omegaI {G : Glob F k} (Q : QL G) {N : ℕ} (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (ω : Q.x.Kˣ →* ℂˣ)
    (hT : Q.Test ω Φ) (hB : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B) : ∃ ω' : Q.x.Kˣ →* ℂˣ, Q.Test ω' Φ ∧ IsUnitaryCharacter₂ ω' := by
  obtain ⟨B, hB⟩ := hB
  by_cases h0 : ∃ s, Φ s ≠ 0
  · obtain ⟨s, hs⟩ := h0
    exact ⟨ω, hT, unitary_character_of_bounded ω (Φ s) hs B fun z => by rw [← hT.2.2.2 z s]; exact hB _⟩
  · push_neg at h0
    refine ⟨1, ⟨hT.1, hT.2.1, hT.2.2.1, fun z s => by simp [h0]⟩, fun z => by simp⟩

end q
end ArtinGaloisProofs.TestFunctionNeighbourhoods

open ArtinGaloisProofs.TestFunctionNeighbourhoods in
theorem ArtinGalois.AutomorphicHeckeAnalysis.KsU.testD3_holds : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3
  intro k _ _ g n r' v D D' hr hD hD' bs bi bs' bi'
  have h2 : 2 * (r' + 1) ≤ 2 * n + 1 := hr.le
  have hr1 : r' + 1 ≤ 2 * n + 1 := by omega
  refine ⟨fun h O hO => ?_, fun h O hO => ?_⟩
  · obtain ⟨ω, E, hT, hU⟩ := hD.2.1 v h
    obtain ⟨ω', E', hT', hU'⟩ := hD'.2.1 v h
    obtain ⟨ω₁, hT₁, hu₁⟩ := omegaS _ _ ω hT (bs h)
    obtain ⟨ω₁', hT₁', hu₁'⟩ := omegaS _ _ ω' hT' (bs' h)
    obtain ⟨VT, hVT, hVT'⟩ := hT.1
    obtain ⟨VT', hWT, hWT'⟩ := hT'.1
    obtain ⟨VE, hVE, hVE'⟩ := E.level
    obtain ⟨VE', hWE, hWE'⟩ := E'.level
    obtain ⟨ε, hε0, hε1, hO', hW⟩ := choose_eps O hO (VT ∩ VT' ∩ VE ∩ VE')
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hVT hWT) hVE) hWE)
    refine ⟨EntrywiseBallAtOne (r' + 1) ε, ω₁, ω₁', E, E', hO', entrywiseBallAtOne_mem_nhds hε0, isCompact_entrywiseBallAtOne ε,
      fun p hp q hq => mul_mem_entrywiseBallAtOne hε0.le hε1.le hp hq, ?_, ?_, hT₁, hU, ?_, hu₁, hT₁', hU', ?_, hu₁'⟩
    · exact split_kernel_condition_of_invariant _ (2 * n) r' h2 hε0.le hε1 _ VT hVT' fun p hp => (hW p hp).1.1.1
    · exact split_kernel_condition_of_invariant _ (2 * n) r' h2 hε0.le hε1 _ VT' hWT' fun p hp => (hW p hp).1.1.2
    · exact splitLevel_of_invariant _ (2 * n) r' hr1 _ E VE hVE' fun p hp => (hW p hp).1.2
    · exact splitLevel_of_invariant _ (2 * n) r' hr1 _ E' VE' hWE' fun p hp => (hW p hp).2
  · obtain ⟨ω, E, hT, hU⟩ := hD.2.2 v h
    obtain ⟨ω', E', hT', hU'⟩ := hD'.2.2 v h
    obtain ⟨ω₁, hT₁, hu₁⟩ := omegaI _ _ ω hT (bi h)
    obtain ⟨ω₁', hT₁', hu₁'⟩ := omegaI _ _ ω' hT' (bi' h)
    obtain ⟨VT, hVT, hVT'⟩ := hT.2.1
    obtain ⟨VT', hWT, hWT'⟩ := hT'.2.1
    obtain ⟨VE, hVE, hVE'⟩ := E.level
    obtain ⟨VE', hWE, hWE'⟩ := E'.level
    obtain ⟨ε, hε0, hε1, hO', hW⟩ := choose_eps O hO (VT ∩ VT' ∩ VE ∩ VE')
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hVT hWT) hVE) hWE)
    refine ⟨EntrywiseBallAtOne (r' + 1) ε, ω₁, ω₁', E, E', hO', entrywiseBallAtOne_mem_nhds hε0, isCompact_entrywiseBallAtOne ε,
      fun p hp q hq => mul_mem_entrywiseBallAtOne hε0.le hε1.le hp hq, ?_, ?_, hT₁, hU, ?_, hu₁, hT₁', hU', ?_, hu₁'⟩
    · exact inert_kernel_condition_of_invariant _ (2 * n) r' h2 hε0.le hε1 _ VT hVT' fun p hp => (hW p hp).1.1.1
    · exact inert_kernel_condition_of_invariant _ (2 * n) r' h2 hε0.le hε1 _ VT' hWT' fun p hp => (hW p hp).1.1.2
    · exact inertLevel_of_invariant _ (2 * n) r' _ E VE hVE' fun p hp => (hW p hp).1.2
    · exact inertLevel_of_invariant _ (2 * n) r' _ E' VE' hWE' fun p hp => (hW p hp).2
