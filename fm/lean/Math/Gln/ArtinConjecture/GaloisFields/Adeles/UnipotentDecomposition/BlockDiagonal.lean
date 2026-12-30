import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnipotentDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs

variable {k : Fld} [NumberField k] {N r : ℕ}

theorem blockTriangular_and_diag_eq_one_of_unipotent {u : RamanujanSelberg.G k r} (hu : u ∈ AdelicUpperUnipotent k r) :
    u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨by simpa using (Matrix.blockTriangular_one), fun i => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun i => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hx.2, hy.2, one_mul]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [hx.1 h, zero_mul]
      · rw [hy.1 h, mul_zero]
    · simp
  | inv x _ hx =>
    haveI : Invertible x.val := x.isUnit.invertible
    have hb : (x⁻¹).val.BlockTriangular id := by
      rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hx.1
    refine ⟨hb, fun i => ?_⟩
    have h1 : ((x⁻¹).val * x.val) i i = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · rwa [hx.2, mul_one] at h1
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [hb h, zero_mul]
      · rw [hx.1 h, mul_zero]
    · simp

def dgM (N r : ℕ) (x₁ x₃ : RamanujanSelberg.G k r) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) := of fun i j : Fin N =>
  if h : i.val < r ∧ j.val < r then (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if h' : N - r ≤ i.val ∧ N - r ≤ j.val then
    (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩
  else if i = j then 1 else 0

theorem blockDiagonalMatrix_one₂ : dgM (k := k) N r 1 1 = 1 := by
  ext i j
  simp only [dgM, of_apply, Units.val_one, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem blockDiagonalMatrix_mul₂ (hr : 2 * r < N) (a₁ a₃ b₁ b₃ : RamanujanSelberg.G k r) :
    dgM N r a₁ a₃ * dgM N r b₁ b₃ = dgM N r (a₁ * b₁) (a₃ * b₃) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · refine Eq.trans (Fintype.sum_of_injective (Fin.castLE (by omega : r ≤ N)) (Fin.castLE_injective _)
      (fun a => (a₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, hi⟩ a * dgM N r b₁ b₃ (Fin.castLE (by omega) a) j)
      _ (fun m hm => ?_) (fun a => ?_)).symm ?_
    · have : ¬ m.val < r := fun h => hm ⟨⟨m.val, h⟩, Fin.ext rfl⟩
      have h0 : dgM N r a₁ a₃ i m = 0 := by
        simp only [dgM, of_apply]
        split_ifs with p q s
        · omega
        · omega
        · subst s; omega
        · rfl
      rw [h0, zero_mul]
    · simp [dgM, hi]
    · by_cases hj : j.val < r
      · simp [dgM, hi, hj, Matrix.mul_apply]
      · have h0 : ∀ a : Fin r, dgM N r b₁ b₃ (Fin.castLE (by omega : r ≤ N) a) j = 0 := fun a => by
          simp only [dgM, of_apply]
          split_ifs with p q s
          · simp only [Fin.val_castLE] at p; omega
          · simp only [Fin.val_castLE] at q; omega
          · rw [← s] at hj; simp only [Fin.val_castLE] at hj; omega
          · rfl
        simp only [h0, mul_zero, Finset.sum_const_zero]
        simp only [dgM, of_apply]
        split_ifs with p q s
        · omega
        · omega
        · subst s; omega
        · rfl
  · by_cases hi' : N - r ≤ i.val
    · let em : Fin r → Fin N := fun a => ⟨a.val + (N - r), by omega⟩
      have hem : Function.Injective em := fun a b h => by
        have := congrArg Fin.val h; simp only [em] at this; exact Fin.ext (by omega)
      refine Eq.trans (Fintype.sum_of_injective em hem
        (fun a => (a₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ a * dgM N r b₁ b₃ (em a) j)
        _ (fun m hm => ?_) (fun a => ?_)).symm ?_
      · have : ¬ N - r ≤ m.val := fun h => hm ⟨⟨m.val - (N - r), by omega⟩, Fin.ext (by simp only [em]; omega)⟩
        have h0 : dgM N r a₁ a₃ i m = 0 := by
          simp only [dgM, of_apply]
          split_ifs with p q s
          · omega
          · omega
          · subst s; omega
          · rfl
        rw [h0, zero_mul]
      · have h2 : N ≤ i.val + r := by omega
        have h3 : N ≤ a.val + (N - r) + r := by omega
        simp [dgM, hi, em, h2, h3]
      · by_cases hj : N - r ≤ j.val
        · have hq : ∀ a : Fin r, ¬ (a.val + (N - r) < r) := fun a => by omega
          have h2 : N ≤ i.val + r := by omega
          have h3 : ∀ a : Fin r, N ≤ a.val + (N - r) + r := fun a => by omega
          have h4 : N ≤ j.val + r := by omega
          simp [dgM, hi, Matrix.mul_apply, em, hq, h2, h3, h4]
        · have h0 : ∀ a : Fin r, dgM N r b₁ b₃ (em a) j = 0 := fun a => by
            simp only [dgM, of_apply, em]
            split_ifs with p q s
            · omega
            · omega
            · have := congrArg Fin.val s; simp only at this; omega
            · rfl
          simp only [h0, mul_zero, Finset.sum_const_zero]
          simp only [dgM, of_apply]
          split_ifs with p q s
          · omega
          · omega
          · subst s; omega
          · rfl
    · have h2 : ¬ N ≤ i.val + r := by omega
      rw [Finset.sum_eq_single i]
      · simp [dgM, hi, h2]
      · intro m _ hm
        simp [dgM, hi, h2, Ne.symm hm]
      · simp

theorem coe_unitOfMatrix_eq (M M' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h : M * M' = 1) (h' : M' * M = 1) [IsCMField k] :
    ((GlobalChoices.un M : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = M := by
  have hu : IsUnit M := ⟨⟨M, M', h, h'⟩, rfl⟩
  simp [GlobalChoices.un, hu]

theorem coe_blockDiagonal [IsCMField k] (hr : 2 * r < N) (x₁ x₃ : RamanujanSelberg.G k r) :
    ((dg N r x₁ x₃ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = dgM N r x₁ x₃ :=
  coe_unitOfMatrix_eq (dgM N r x₁ x₃) (dgM N r x₁⁻¹ x₃⁻¹) (by rw [blockDiagonalMatrix_mul₂ hr]; simp [blockDiagonalMatrix_one₂]) (by rw [blockDiagonalMatrix_mul₂ hr]; simp [blockDiagonalMatrix_one₂])

theorem blockDiagonalElement_inv [IsCMField k] (hr : 2 * r < N) (x₁ x₃ : RamanujanSelberg.G k r) :
    (dg N r x₁ x₃ : RamanujanSelberg.G k N)⁻¹ = dg N r x₁⁻¹ x₃⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, coe_blockDiagonal hr, coe_blockDiagonal hr, blockDiagonalMatrix_mul₂ hr]
  simp [blockDiagonalMatrix_one₂]

theorem blockDiagonalMatrix_diag_and_support {x₁ x₃ : RamanujanSelberg.G k r} (h₁ : x₁ ∈ AdelicUpperUnipotent k r) (h₃ : x₃ ∈ AdelicUpperUnipotent k r) (i : Fin N) :
    dgM N r x₁ x₃ i i = 1 ∧ ∀ j, i ≠ j → dgM N r x₁ x₃ i j ≠ 0 →
      i < j ∧ ((i.val < r ∧ j.val < r) ∨ (N - r ≤ i.val ∧ N - r ≤ j.val)) := by
  constructor
  · simp only [dgM, of_apply]
    split_ifs
    · exact (blockTriangular_and_diag_eq_one_of_unipotent h₁).2 _
    · exact (blockTriangular_and_diag_eq_one_of_unipotent h₃).2 _
    · rfl
  · intro j hij h
    simp only [dgM, of_apply] at h
    split_ifs at h with p q
    · refine ⟨lt_of_le_of_ne (le_of_not_gt fun hlt => h ((blockTriangular_and_diag_eq_one_of_unipotent h₁).1 ?_)) hij, Or.inl p⟩
      exact hlt
    · refine ⟨lt_of_le_of_ne (le_of_not_gt fun hlt => h ((blockTriangular_and_diag_eq_one_of_unipotent h₃).1 ?_)) hij, Or.inr q⟩
      show (⟨j.val - (N - r), _⟩ : Fin r) < ⟨i.val - (N - r), _⟩
      simp only [Fin.mk_lt_mk]
      have : j.val < i.val := hlt
      omega
    · exact absurd rfl h

end ArtinGaloisProofs.DiagonalConjugationMeasure
