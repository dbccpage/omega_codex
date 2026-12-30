import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.ScalarOnRankOneSquares
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.RankOneBracketEquivariantMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.CommutantOnHyperbolicPlane

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K

theorem commutantOfTransvections_holds : CommutantOfTransvections := by
  unfold CommutantOfTransvections ForAllMatrixSizesFromThree
  intro K m _ _ _ _ hm Ω D hΩ hd h
  have hu : IsUnit Ω.det := isUnit_iff_ne_zero.2 hd
  obtain ⟨i₀⟩ : Nonempty m := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : m → K, x₀ ≠ 0 := ⟨Pi.single i₀ 1, by simp⟩
  obtain ⟨y₀, h1⟩ := exists_alternatingFormOfMatrix_eq_one hu hx₀
  have h1' : alternatingFormOfMatrix Ω y₀ x₀ = -1 := by rw [alternatingFormOfMatrix_antisymm hΩ, h1]
  obtain ⟨c, hc⟩ := exists_scalar_on_rank_one_squares hΩ h h1
  obtain ⟨Ψ₁, hΨ₁⟩ : ∃ f : Matrix m m K →ₗ[K] Matrix m m K, f = pr D - c • LinearMap.id := ⟨_, rfl⟩
  have hF1 : CommutesWithRankOneBrackets Ω Ψ₁ := by
    rw [hΨ₁]; exact commutesWithRankOneBrackets_sub (fun v b => (map_bracket_and_sandwich_rank_one_square hΩ h v b).1) (commutesWithRankOneBrackets_smul c commutesWithRankOneBrackets_id)
  have hz1 : ∀ v, Ψ₁ (rankOneOfForm Ω v v) = 0 := fun v => by rw [hΨ₁]; simp [hc]
  obtain ⟨l, μ, hZ⟩ := exists_eq_plane_projector_add_scalar hΩ hu h1 (Z := Ψ₁ (rankOneOfForm Ω x₀ y₀)) fun v o => by
    have e := hF1 v (rankOneOfForm Ω x₀ y₀)
    rw [rankOneOfForm_self_commutator, map_sub, map_smul, map_smul] at e
    rw [← sub_eq_zero, ← e]
    rcases o with ⟨a, b⟩ | rfl | rfl | rfl
    · rw [alternatingFormOfMatrix_antisymm hΩ y₀ v, a, b]; simp
    · simp [alternatingFormOfMatrix_self hΩ, h1', hz1]
    · simp [alternatingFormOfMatrix_self hΩ, hz1]
    · simp [alternatingFormOfMatrix_add_left, alternatingFormOfMatrix_add_right, alternatingFormOfMatrix_self hΩ, h1', rankOneOfForm_add_left, rankOneOfForm_add_right, hz1]
  obtain ⟨Ψ, hΨ⟩ : ∃ f : Matrix m m K →ₗ[K] Matrix m m K,
      f = Ψ₁ - (μ - l) • (LinearMap.id + formAdjointMap Ω) - (-μ) • traceSmulOne := ⟨_, rfl⟩
  have hF : CommutesWithRankOneBrackets Ω Ψ := by
    rw [hΨ]; exact commutesWithRankOneBrackets_sub (commutesWithRankOneBrackets_sub hF1 (commutesWithRankOneBrackets_smul _ (commutesWithRankOneBrackets_add commutesWithRankOneBrackets_id (commutesWithRankOneBrackets_formAdjointMap hΩ hu)))) (commutesWithRankOneBrackets_smul _ commutesWithRankOneBrackets_traceSmulOne)
  have hz : ∀ v, Ψ (rankOneOfForm Ω v v) = 0 := fun v => by
    rw [hΨ]; simp [hz1, formAdjointMap_apply, traceSmulOne_apply, form_adjoint_rankOneOfForm hΩ hu, trace_rankOneOfForm, alternatingFormOfMatrix_self hΩ]
  have h0 : Ψ (rankOneOfForm Ω x₀ y₀) = 0 := by
    rw [hΨ]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, formAdjointMap_apply, traceSmulOne_apply,
      form_adjoint_rankOneOfForm hΩ hu, trace_rankOneOfForm, h1', hZ]
    module
  have huq := map_rankOneOfForm_eq_zero_of_one_value hΩ hF hz h1 h0
  have hall : ∀ X, Ψ X = 0 := fun X => by
    rw [matrix_eq_sum_single X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have e : single i j (X i j) = X i j • rankOneOfForm Ω (Pi.single i 1) (Pi.single j 1 ᵥ* Ω⁻¹) := by
      rw [rankOneOfForm, vecMul_vecMul, Ω.nonsing_inv_mul hu, vecMul_one, ← single_eq_single_vecMulVec_single, smul_single,
        smul_eq_mul, mul_one]
    rw [e, map_smul, huq, smul_zero]
  refine ⟨c + (μ - l), -μ, μ - l, fun X => ?_⟩
  have e := hall X
  rw [hΨ, hΨ₁] at e
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, formAdjointMap_apply, traceSmulOne_apply] at e
  rw [← sub_eq_zero, ← e]
  module
end ProPGrothendieck.BigImage₂
