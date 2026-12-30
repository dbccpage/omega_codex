import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Blocks

namespace ArtinSoluble
open Matrix

variable {R R' ν : Type} [CommRing R] [CommRing R'] [Fintype ν] [DecidableEq ν]

structure IsLineMat (τ φ : Matrix ν ν R) (ℓ : ν → R) (X Y : R) : Prop where
  vecMul_τ : ℓ ᵥ* τ = (1 + X) • ℓ
  vecMul_φ : ℓ ᵥ* φ = (1 - Y) • ℓ
  exists_unit : ∃ e, ℓ ⬝ᵥ e = 1 ∧ IsUnit (φ - 1 + (1 + Y) • vecMulVec e ℓ)

variable {τ φ : Matrix ν ν R} {ℓ : ν → R} {X Y : R}

theorem isLineMat_iff : IsLineMat τ φ ℓ X Y ↔ IsBlock (toLin' τ) (toLin' φ) (dotProductBilin R R ℓ) X Y := by
  have key : ∀ e : ν → R, IsUnit (φ - 1 + (1 + Y) • vecMulVec e ℓ) ↔ Function.Bijective
      ⇑(toLin' φ - 1 + (1 + Y) • LinearMap.toSpanSingleton R _ e ∘ₗ dotProductBilin R R ℓ) := fun e => by
    rw [← Module.End.isUnit_iff, ← isUnit_toLin'_iff, map_add, map_sub, map_smul, toLin'_one]
    congr! 3
    ext i j; simp [vecMulVec_apply, mul_comm]
  constructor
  · rintro ⟨h1, h2, e, he, hu⟩
    exact .of_bijective _ (by simp [he]) (by simp [dotProduct_mulVec, h1]) (by simp [dotProduct_mulVec, h2])
      ((key e).1 hu)
  · intro b
    obtain ⟨e, he : ℓ ⬝ᵥ e = 1⟩ := b.surj 1
    exact ⟨dotProduct_eq _ _ fun v => by simpa [dotProduct_mulVec] using b.map_τ v,
      dotProduct_eq _ _ fun v => by simpa [dotProduct_mulVec] using b.map_φ v, e, he,
      (key e).2 (b.bijective _ (by simp [he]))⟩

namespace IsLineMat

theorem isBlock (h : IsLineMat τ φ ℓ X Y) : IsBlock (toLin' τ) (toLin' φ) (dotProductBilin R R ℓ) X Y :=
  isLineMat_iff.1 h

theorem isUnit (h : IsLineMat τ φ ℓ X Y) {e : ν → R} (he : ℓ ⬝ᵥ e = 1) :
    IsUnit (φ - 1 + (1 + Y) • vecMulVec e ℓ) := by
  have := h.isBlock.bijective (LinearMap.toSpanSingleton R _ e) (by simp [he])
  rw [← Module.End.isUnit_iff] at this
  rw [← isUnit_toLin'_iff, map_add, map_sub, map_smul, toLin'_one]
  convert this using 3
  ext i j; simp [vecMulVec_apply, mul_comm]

theorem map (h : IsLineMat τ φ ℓ X Y) (f : R →+* R') : IsLineMat (τ.map f) (φ.map f) (f ∘ ℓ) (f X) (f Y) := by
  obtain ⟨h1, h2, e, he, hu⟩ := h
  refine ⟨?_, ?_, f ∘ e, by rw [← RingHom.map_dotProduct, he, map_one], ?_⟩
  · ext i; rw [← RingHom.map_vecMul, h1]; simp
  · ext i; rw [← RingHom.map_vecMul, h2]; simp
  · convert hu.map f.mapMatrix using 1
    rw [map_add, map_sub, map_one]; congr 1
    ext i j; simp [vecMulVec_apply]

theorem smul (h : IsLineMat τ φ ℓ X Y) {a : R} (ha : IsUnit a) : IsLineMat τ φ (a • ℓ) X Y := by
  rw [isLineMat_iff, map_smul]; exact h.isBlock.smul ha

theorem conj (h : IsLineMat τ φ ℓ X Y) {P P' : Matrix ν ν R} (hP : P' * P = 1) :
    IsLineMat (P * τ * P') (P * φ * P') (ℓ ᵥ* P') X Y := by
  obtain ⟨h1, h2, e, he, hu⟩ := h
  have hP' := mul_eq_one_comm.1 hP
  have k : ∀ a, ℓ ᵥ* P' ᵥ* (P * a * P') = ℓ ᵥ* a ᵥ* P' := fun a => by simp [← mul_assoc, hP]
  refine ⟨by rw [k, h1, smul_vecMul], by rw [k, h2, smul_vecMul], P *ᵥ e, by simp [dotProduct_mulVec, hP, he], ?_⟩
  convert ((IsUnit.of_mul_eq_one _ hP').mul hu).mul (.of_mul_eq_one _ hP) using 1
  simp [mul_add, add_mul, mul_sub, sub_mul, hP', mul_vecMulVec, vecMulVec_mul]

theorem exists_fixed (h : IsLineMat τ φ ℓ X 0) : ∃ e, ℓ ⬝ᵥ e = 1 ∧ φ *ᵥ e = e := h.isBlock.exists_fixed 1

theorem dual (h : IsLineMat τ φ ℓ X 0) {φ' : Matrix ν ν R} (hφ : φ' * φ = 1) {e : ν → R} (he : ℓ ⬝ᵥ e = 1)
    (hf : φ *ᵥ e = e) : IsLineMat 1 φ'ᵀ e 0 0 := by
  have h1 : φ' *ᵥ e = e := by conv_lhs => rw [← hf, mulVec_mulVec, hφ, one_mulVec]
  have h2 : ℓ ᵥ* φ = ℓ := by simpa using h.vecMul_φ
  have hu := h.isUnit he
  refine ⟨by simp, by simp [vecMul_transpose, h1], ℓ, by rwa [dotProduct_comm], ?_⟩
  rw [← isUnit_transpose]
  simp only [add_zero, one_smul, transpose_add, transpose_sub, transpose_transpose, transpose_one,
    transpose_vecMulVec] at hu ⊢
  have a1 : φ' * vecMulVec e ℓ = vecMulVec e ℓ := by rw [mul_vecMulVec, h1]
  have a2 : vecMulVec e ℓ * φ = vecMulVec e ℓ := by rw [vecMulVec_mul, h2]
  have a3 : vecMulVec e ℓ * vecMulVec e ℓ = vecMulVec e ℓ := by rw [vecMulVec_mul_vecMulVec, he, one_smul]
  generalize vecMulVec e ℓ = E at *
  have : IsUnit (E + E - φ') := .of_mul_eq_one (E + E - φ) (by
    simp only [mul_add, add_mul, mul_sub, sub_mul, a1, a2, a3, hφ]; abel)
  convert this.mul hu using 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, a1, a2, a3, hφ, mul_one]; abel

theorem of_diagonal {t d : ν → R} (i : ν) (ht : t i = 1 + X) (hd : d i = 1 - Y) (hu : ∀ j ≠ i, IsUnit (d j - 1)) :
    IsLineMat (diagonal t) (diagonal d) (Pi.single i 1) X Y := by
  refine ⟨?_, ?_, Pi.single i 1, by simp, ?_⟩
  · ext j; by_cases h : j = i <;> simp [h, ht]
  · ext j; by_cases h : j = i <;> simp [h, hd]
  · have : IsUnit (diagonal fun j => if j = i then 1 else d j - 1) :=
      isUnit_diagonal.2 (Pi.isUnit_iff.2 fun j => by by_cases h : j = i <;> simp [h, hu])
    convert this using 1
    ext j k
    by_cases h : j = k
    · subst h; by_cases h : j = i <;> simp [vecMulVec_apply, h, hd]
    · by_cases h' : k = i
      · subst h'; simp [vecMulVec_apply, h]
      · simp [vecMulVec_apply, h, h']

end IsLineMat
end ArtinSoluble
