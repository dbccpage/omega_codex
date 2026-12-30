import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.CornerFormula
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n}

def edgeCoeffLinear (C : Cut n) (k : Type) [Field k] : (MatrixVectorAlgebra n k × k) →ₗ[k] k where
  toFun v := v.1.u (j0 C)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem edgeCoeffLinear_apply (k : Type) [Field k] (v : MatrixVectorAlgebra n k × k) : edgeCoeffLinear C k v = v.1.u (j0 C) := rfl

theorem main {k E Γ : Type} [Field k] [AddCommGroup E] [Module k E] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k) (hX : ∀ g, IsUnit (X g))
    (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
    (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0) (hγu : ∀ j, (X γ).u j = 0)
    (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
    (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E)
    (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (Ring.inverse (X g) * a.1 * X g, a.2))
    (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, (Ring.inverse (X g) * a.1 * X g, a.2) = a → y g a = 0) :
    ∃ φ : MatrixVectorAlgebra n k × k →ₗ[k] E, ∀ g, ∀ a ∈ hMod' C k, y g a = φ (Ring.inverse (X g) * a.1 * X g, a.2) - φ a := by
  classical
  simp only [act_eq X hX] at hy hinv ⊢
  have hγsep : (toMat 0 (X γ).y).charpoly.Separable :=
    sep_of_distinct X γ fun i l hil h => d_pow_ne X γ hind hil 1 one_pos (by simpa using h)
  obtain ⟨φ0, hφ0⟩ := normalize X y hinv γ hγsep
  let y' : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E := fun g => y g - (φ0 ∘ₗ act X g - φ0)
  have hy'a : ∀ g a, y' g a = y g a - (φ0 (act X g a) - φ0 a) := fun _ _ => rfl
  have hy' : ∀ g h, ∀ a ∈ hMod' C k, y' (g * h) a = y' g a + y' h (act X g a) := by
    intro g h a ha
    rw [hy'a, hy'a, hy'a, hy g h a ha, act_mul]; abel
  have hinv' : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y' g a = 0 := by
    intro g hg a ha hfix
    rw [hy'a, hinv g hg a ha hfix, hfix, sub_self, sub_zero]
  have hyγ : ∀ a ∈ hMod' C k, y' γ a = 0 := by
    intro a ha; rw [hy'a, hφ0 a ha, sub_self]
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (Λ C X)
    (LinearMap.range_eq_top.2 (Λ_surj X γ hγ hind hspan))
  set c := Ψ y' (Matrix.single (E0 C) (E1 C) 1) (R ⟨Matrix.single (E1 C) (E0 C) 1, isLowerOffBlock_single (by simp [j0])⟩)
  have hsg : (sg C : k) * sg C = 1 := by unfold sg; split_ifs <;> ring
  refine ⟨φ0 + (edgeCoeffLinear C k).smulRight ((sg C : k) • c), fun g a ha => ?_⟩
  have key : y' g a = (edgeCoeffLinear C k (act X g a) - edgeCoeffLinear C k a) • ((sg C : k) • c) := by
    have hP := isUpperOffBlock_upperOffBlockPart (e := C.edge) a.1.y
    have hM := isLowerOffBlock_lowerOffBlockPart (e := C.edge) a.1.y
    have yP : y' g (ofX (upperOffBlockPart C.edge a.1.y)) = (upperOffBlockPart C.edge a.1.y (E0 C) (E1 C) * b' C X g (E1 C) (E0 C)) • c := by
      rw [← Φ_b' X γ hγ hind hspan y' hy' hinv' hyγ R hR hP g]
      exact Φ_formula X γ hγ hind hspan y' hy' hinv' hyγ R hR hP _
    have yM : y' g (ofX (lowerOffBlockPart C.edge a.1.y)) = (a' C X g (E0 C) (E1 C) * lowerOffBlockPart C.edge a.1.y (E1 C) (E0 C)) • c := by
      have := Φ_a' X γ hγ hind y' hy' hinv' hyγ R hR g ⟨lowerOffBlockPart C.edge a.1.y, hM⟩
      rw [← this]
      exact Φ_formula X γ hγ hind hspan y' hy' hinv' hyγ R hR (isUpperOffBlock_upperCocycle X g) _
    have hA : y' g (ofX (a' C X g)) = (a' C X g (E0 C) (E1 C) * b' C X g (E1 C) (E0 C)) • c := by
      rw [← Φ_b' X γ hγ hind hspan y' hy' hinv' hyγ R hR (isUpperOffBlock_upperCocycle X g) g]
      exact Φ_formula X γ hγ hind hspan y' hy' hinv' hyγ R hR (isUpperOffBlock_upperCocycle X g) _
    have yU : y' g (uT C k) = -((a' C X g (E0 C) (E1 C) * b' C X g (E1 C) (E0 C)) • c) := by
      rw [← hA]; exact eq_neg_of_add_eq_zero_left (step4 X γ hγ hind y' hy' hinv' hyγ g)
    have yZ := cocycle_edgeCentral_eq_zero X y' hy' hinv' γ hγ hind hyγ g
    have h11 := diag_inv_mul X g (E1 C)
    have u1 : edgeCoeffLinear C k (uT C k) = 0 := by rw [edgeCoeffLinear_apply]; simp [uT]
    have u2 : ∀ Y : Mat n k, edgeCoeffLinear C k (ofX Y) = 0 := fun Y => by rw [edgeCoeffLinear_apply]; simp [ofX]
    have u3 : edgeCoeffLinear C k (edgeElement C k) = 1 := by rw [edgeCoeffLinear_apply]; simp [edgeElement]
    have hdec := decomp ha
    set t := a.2
    set P := upperOffBlockPart C.edge a.1.y
    set M := lowerOffBlockPart C.edge a.1.y
    set w := a.1.u (j0 C)
    rw [hdec]
    simp only [map_add, map_smul, action_eq_offBlock_expansion, act_ofX_of_isUpperOffBlock X g hP, act_ofM X g hM, act_edgeCentral, map_sub, yU, yP, yM, yZ, u1, u2, u3,
      smul_zero, add_zero, smul_eq_mul, mul_one, zero_add, zero_sub, mul_zero]
    rw [a'_corner, b'_corner]
    linear_combination (norm := module) (-(t * (sg C : k) * (sg C : k) * (X g).y (E0 C) (E1 C) * (X g⁻¹).y (E1 C) (E0 C)) * h11) • c
  have e1 : y g a = y' g a + (φ0 (act X g a) - φ0 a) := by rw [hy'a]; abel
  rw [e1, key]
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply]
  rw [sub_smul]; abel

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
