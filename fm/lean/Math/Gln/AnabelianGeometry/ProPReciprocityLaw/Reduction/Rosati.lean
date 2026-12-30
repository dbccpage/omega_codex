import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction.Rosati
open Matrix Family

variable {g g' g'' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
  {Ω'' : Matrix (Fin g'') (Fin g'') ℂ}

theorem transpose_riemannForm (R : Type) [Ring R] : (riemannForm R g)ᵀ = -riemannForm R g := by
  ext i j
  simp only [riemannForm, transpose_apply, reindex_apply, submatrix_apply, Matrix.neg_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [Matrix.one_apply, eq_comm]

theorem riemannForm_mul_riemannForm (R : Type) [Ring R] : riemannForm R g * riemannForm R g = -1 := by
  have : fromBlocks 0 1 (-1) 0 * fromBlocks 0 1 (-1) 0 = (-1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) := by
    simp [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp [riemannForm, this, submatrix_neg]

theorem map_riemannForm {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    (riemannForm R g).map f = riemannForm S g := by
  simp [riemannForm, ← submatrix_map, fromBlocks_map, Matrix.map_neg]

theorem mem_of_mul_eq_one {d : ℕ} {S : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ)}
    {u v : Matrix (Fin d) (Fin d) ℚ} (hu : u ∈ S) (h : u * v = 1) : v ∈ S := by
  have h₀ : u.charpoly.coeff 0 ≠ 0 :=
    right_ne_zero_of_mul (u.det_eq_sign_charpoly_coeff ▸ det_ne_zero_of_right_inverse h)
  have := congrArg (· * v) u.aeval_self_charpoly
  rw [← u.charpoly.divX_mul_X_add] at this
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_mul, mul_assoc, h, mul_one,
    zero_mul, ← Algebra.smul_def] at this
  rw [← inv_smul_smul₀ h₀ v, eq_neg_of_add_eq_zero_right this]
  exact S.smul_mem (S.neg_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 hu)
    (Polynomial.aeval_mem_adjoin_singleton ℚ u))) _

variable (Ω Ω') in
def IsRationalHom (α : Matrix (Fin (g' + g')) (Fin (g + g)) ℚ) : Prop :=
  ∃ A : Matrix (Fin g') (Fin g) ℂ, periods Ω' * α.map (Rat.castHom ℂ) = A * periods Ω

theorem exists_eq_mul_periods_iff (hΩ : Ω.IsSymm) (X : Matrix (Fin g') (Fin (g + g)) ℂ) :
    (∃ A : Matrix (Fin g') (Fin g) ℂ, X = A * periods Ω) ↔ X * riemannForm ℂ g * (periods Ω)ᵀ = 0 := by
  have h₁ : periods Ω = (fromCols Ω 1).submatrix id finSumFinEquiv.symm := by
    ext i j
    induction j using Fin.addCases <;>
      simp [periods, -Fin.natAdd_eq_addNat, Matrix.one_apply, Pi.single_apply, eq_comm]
  have h₂ (Y Z : Matrix (Fin g') (Fin g) ℂ) : (fromCols Y Z).submatrix id finSumFinEquiv.symm *
      riemannForm ℂ g * (periods Ω)ᵀ = Y - Z * Ω := by
    simp [h₁, riemannForm, transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows, hΩ.eq,
      neg_add_eq_sub]
  have h₃ (A : Matrix (Fin g') (Fin g) ℂ) :
      A * periods Ω = (fromCols (A * Ω) A).submatrix id finSumFinEquiv.symm := by
    rw [h₁]
    exact congrArg (submatrix · id finSumFinEquiv.symm) (by simp : A * fromCols Ω 1 = _)
  refine ⟨fun ⟨A, h⟩ => by rw [h, h₃, h₂, sub_self], fun h => ?_⟩
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z, (fromCols Y Z).submatrix id finSumFinEquiv.symm = X :=
    ⟨(X.submatrix id finSumFinEquiv).toCols₁, (X.submatrix id finSumFinEquiv).toCols₂, by simp⟩
  rw [h₂, sub_eq_zero] at h
  exact ⟨Z, by rw [h₃, h]⟩

def adjoint {R : Type} [Ring R] (α : Matrix (Fin (g' + g')) (Fin (g + g)) R) :
    Matrix (Fin (g + g)) (Fin (g' + g')) R :=
  (riemannForm R g)ᵀ * αᵀ * riemannForm R g'

theorem map_adjoint {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (α : Matrix (Fin (g' + g')) (Fin (g + g)) R) : (adjoint α).map f = adjoint (α.map f) := by
  simp only [adjoint, Matrix.map_mul, transpose_map, map_riemannForm]

namespace IsRationalHom
variable {α : Matrix (Fin (g' + g')) (Fin (g + g)) ℚ}

theorem of_isHom {φ} (h : IsHom Ω Ω' φ) : IsRationalHom Ω Ω' (φ.map Int.cast) := by
  simpa [IsRationalHom, IsHom, Function.comp_def] using h

theorem one : IsRationalHom Ω Ω 1 := ⟨1, by simp⟩

theorem smul (h : IsRationalHom Ω Ω' α) (c : ℚ) : IsRationalHom Ω Ω' (c • α) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨c • A, by rw [Matrix.map_smul _ _ (map_rat_smul _ c), Matrix.mul_smul, hA, Matrix.smul_mul]⟩

theorem mul {β} (hβ : IsRationalHom Ω' Ω'' β) (hα : IsRationalHom Ω Ω' α) :
    IsRationalHom Ω Ω'' (β * α) := by
  obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro hα hβ
  exact ⟨B * A, by rw [Matrix.map_mul, ← Matrix.mul_assoc, hB, Matrix.mul_assoc, hA, Matrix.mul_assoc]⟩

protected theorem adjoint (h : IsRationalHom Ω Ω' α) (hΩ : Ω.IsSymm) (hΩ' : Ω'.IsSymm) :
    IsRationalHom Ω' Ω (adjoint α) := by
  have := congrArg transpose ((exists_eq_mul_periods_iff hΩ _).1 h)
  rw [IsRationalHom, exists_eq_mul_periods_iff hΩ', map_adjoint]
  simpa [adjoint, Matrix.mul_assoc, riemannForm_mul_riemannForm] using this

end IsRationalHom

variable (Ω) in
def endomorphisms : Subalgebra ℚ (Matrix (Fin (g + g)) (Fin (g + g)) ℚ) where
  carrier := {α | IsRationalHom Ω Ω α}
  mul_mem' := IsRationalHom.mul
  add_mem' := fun ⟨A, hA⟩ ⟨B, hB⟩ =>
    ⟨A + B, by rw [Matrix.map_add _ (map_add _), Matrix.mul_add, hA, hB, Matrix.add_mul]⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact IsRationalHom.one.smul c

theorem exists_cayley (hΩ : Ω.IsSymm) (hΩ' : Ω'.IsSymm) {φ} (h : IsHom Ω Ω' φ) :
    ∃ u ∈ endomorphisms Ω, (∃ v, u * v = 1) ∧
      letI α := (4 : ℚ) • (φ.map (Int.cast : ℤ → ℚ) * u)
      letI β := (2 : ℚ) • u - 1
      αᵀ * riemannForm ℚ g' * α + βᵀ * riemannForm ℚ g * β = riemannForm ℚ g := by
  have h₀ : det (1 + 4 • (adjoint φ * φ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) ≠ 0 := fun h₀ => by
    have := (Int.castRingHom (ZMod 2)).map_det (1 + 4 • (adjoint φ * φ))
    rw [h₀, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2), show ((4 : ℕ) : ZMod 2) = 0 from rfl] at this
    simp at this
  have hψ : IsRationalHom Ω Ω' (φ.map (Int.castRingHom ℚ)) := .of_isHom h
  rw [← map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective, RingHom.map_det, map_add, map_one,
    map_nsmul, RingHom.mapMatrix_apply, Matrix.map_mul, map_adjoint] at h₀
  rw [Int.coe_castRingHom] at h₀ hψ
  generalize φ.map (Int.cast : ℤ → ℚ) = ψ at *
  obtain ⟨u, hu⟩ : ∃ u, (1 + 4 • (adjoint ψ * ψ)) * u = 1 := ⟨_, mul_nonsing_inv _ h₀.isUnit⟩
  have hS : adjoint ψ * ψ ∈ endomorphisms Ω := (hψ.adjoint hΩ hΩ').mul hψ
  refine ⟨u, mem_of_mul_eq_one (add_mem (one_mem _) (nsmul_mem hS _)) hu, ⟨_, mul_eq_one_comm.1 hu⟩, ?_⟩
  have h₁ := congrArg (riemannForm ℚ g * ·) hu
  simp only [adjoint, transpose_riemannForm, Matrix.mul_add, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, riemannForm_mul_riemannForm, neg_neg, Matrix.one_mul, Matrix.mul_one] at h₁
  have h₂ := congrArg (uᵀ * ·) h₁
  have h₃ := congrArg transpose h₂
  simp only [transpose_mul, transpose_add, transpose_smul, transpose_sub, transpose_one, transpose_transpose,
    transpose_riemannForm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one] at h₂ h₃ ⊢
  linear_combination (norm := module) (2 : ℚ) • h₂ - (2 : ℚ) • h₃

end MainClauses.AnabelianReciprocity.ProP.Reduction.Rosati
