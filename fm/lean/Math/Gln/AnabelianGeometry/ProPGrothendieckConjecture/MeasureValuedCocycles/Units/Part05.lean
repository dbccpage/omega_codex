import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem thH5 : H5 := by
  classical
  intro X ι M _ _ _ b lg θ Θ c hli hc h0 hθ hΘ
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  let S : (X → ℝ) →ₗ[ℝ] ℝ := ∑ x, LinearMap.proj x
  have hS : ∀ v, S v = ∑ x, v x := fun v => by simp [S]
  let v : ι ⊕ Unit → X → ℝ := Sum.elim (fun i => lg (b i)) fun _ => Pi.single x₀ 1
  have v1 : ∀ i, S (v (.inl i)) = 0 := fun i => by rw [hS]; exact h0 _
  have v2 : ∀ i, S (v (.inr i)) = 1 := fun i => by rw [hS]; simp [v]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : g (.inr ()) = 0 := by
      simpa [Fintype.sum_sum_type, v1, v2] using congrArg S hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, h1, zero_smul, add_zero] at hg
    have h2 := Fintype.linearIndependent_iff.1 hli (fun i => g (.inl i)) hg
    rintro (i | i)
    · exact h2 i
    · exact h1
  let B := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hc])
  have hB : ∀ i, B i = v i := fun i => by simp [B]
  have hr : ∀ w, B.repr w (.inr ()) = S w := fun w => by
    have : B.coord (.inr ()) = S := B.ext fun i => by
      rcases i with i | i
      · rw [Module.Basis.coord_apply, B.repr_self, hB, v1]; simp
      · rw [Module.Basis.coord_apply, B.repr_self, hB, v2]; simp
    exact LinearMap.congr_fun this w
  let A := LinearMap.toMatrix B B Θ
  have a21 : A.toBlocks₂₁ = 0 := by
    ext i j
    simp only [A, Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.zero_apply]
    rw [hr, hS, hΘ, ← hS, hB, v1, mul_zero]
  have a22 : A.toBlocks₂₂.det = c := by
    rw [Matrix.det_unique]
    simp only [A, Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply]
    rw [hr, hS, hΘ, ← hS, hB, v2, mul_one]
  have a11 : A.toBlocks₁₁ = (LinearMap.toMatrix b b θ).map (Int.castRingHom ℝ) := by
    ext i j
    simp only [A, Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.map_apply]
    have : Θ (B (.inl j)) = ∑ l, (b.repr (θ (b j)) l : ℝ) • B (.inl l) := by
      simp only [hB, v, Sum.elim_inl]
      rw [← hθ]
      conv_lhs => rw [← b.sum_repr (θ (b j))]
      simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    rw [this]
    simp [Finsupp.single_apply]
  rw [← LinearMap.det_toMatrix B, ← LinearMap.det_toMatrix b]
  change A.det = _
  rw [← A.fromBlocks_toBlocks, a21, Matrix.det_fromBlocks_zero₂₁, a22, a11, mul_comm]
  congr 1
  exact ((Int.castRingHom ℝ).map_det _).symm
end ProPGrothendieck.MeasureValuedCocycles
