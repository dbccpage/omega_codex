import Mathlib

namespace ArtinSoluble.KernelFrame

open Matrix Module

variable {R R' k m n ι κ : Type} [CommRing R] [CommRing R'] [Field k]
  [Fintype m] [Fintype n] [Fintype ι] [Fintype κ] [DecidableEq m] [DecidableEq n] [DecidableEq ι] [DecidableEq κ]

theorem exists_minor (B : Matrix m n k) (h : ∀ v, B *ᵥ v = 0 → v = 0) :
    ∃ a : n → m, (B.submatrix a id).det ≠ 0 := by
  have hr : B.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 h)]; simp
  obtain ⟨I, a, ha, hs, hl⟩ := exists_linearIndependent' k B.row
  have := Fintype.ofInjective a ha
  have e : n ≃ I := Fintype.equivOfCardEq (by
    rw [← hr, rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hl])
  refine ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  exact hl.comp e e.injective

theorem exists_left_inv (π : R →+* k) [IsLocalHom π] (B : Matrix m n R) (h : ∀ v, B.map π *ᵥ v = 0 → v = 0) :
    ∃ C : Matrix n m R, C * B = 1 := by
  obtain ⟨a, ha⟩ := exists_minor _ h
  have hu : IsUnit (B.submatrix a id).det := isUnit_of_map_unit π _ (by rw [π.map_det]; exact ha.isUnit)
  refine ⟨(B.submatrix a id)⁻¹ * (1 : Matrix m m R).submatrix a id, ?_⟩
  have : (1 : Matrix m m R).submatrix a id * B = B.submatrix a id := by
    ext i j; simp [mul_apply, one_apply]
  rw [Matrix.mul_assoc, this, nonsing_inv_mul _ hu]

theorem exists_right_inv (π : R →+* k) [IsLocalHom π] (B : Matrix m n R)
    (h : Function.Surjective (B.map π).mulVec) : ∃ C : Matrix n m R, B * C = 1 := by
  obtain ⟨D, hD⟩ := mulVec_surjective_iff_exists_right_inverse.1 h
  obtain ⟨C, hC⟩ := exists_left_inv π Bᵀ fun v hv => by
    rw [transpose_map, mulVec_transpose] at hv
    rw [← vecMul_one v, ← hD, ← vecMul_vecMul, hv, zero_vecMul]
  exact ⟨Cᵀ, by simpa using congrArg transpose hC⟩

def IsKer (B : Matrix m n R) (N : Matrix n ι R) : Prop :=
  ∃ (C : Matrix n m R) (D : Matrix ι n R), B * C = 1 ∧ B * N = 0 ∧ D * N = 1 ∧ C * B + N * D = 1

theorem exists_isKer [IsLocalRing R] (B : Matrix m n R) (C : Matrix n m R) (hC : B * C = 1)
    (hc : Fintype.card n = Fintype.card m + Fintype.card ι) : ∃ N : Matrix n ι R, IsKer B N := by
  let K := LinearMap.ker B.mulVecLin
  let r : (n → R) →ₗ[R] K := (1 - C * B).mulVecLin.codRestrict K fun v => by
    change B *ᵥ ((1 - C * B) *ᵥ v) = 0
    rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hC]; simp
  have hr' : ∀ v, (r v : n → R) = v - C *ᵥ (B *ᵥ v) := fun v => by
    change (1 - C * B) *ᵥ v = _
    simp [sub_mulVec]
  have hK : ∀ v : K, B *ᵥ v.1 = 0 := fun v => v.2
  have hr : ∀ v : K, r v = v := fun v => Subtype.ext (by rw [hr', hK]; simp)
  have hBC : ∀ v, B *ᵥ (C *ᵥ v) = v := fun v => by simp [hC]
  have : Module.Finite R K := .of_surjective r fun v => ⟨v, hr v⟩
  have : Module.Projective R K := .of_split K.subtype r (LinearMap.ext hr)
  have : Module.Free R K := Module.free_of_flat_of_isLocalRing
  have e0 : (n → R) ≃ₗ[R] (m → R) × K :=
    { __ := B.mulVecLin.prod r
      invFun := fun x => C *ᵥ x.1 + x.2
      left_inv := fun v => by simp [hr']
      right_inv := fun x => Prod.ext (by simp [mulVec_add, hC, hK]) (Subtype.ext (by
        change (r _ : n → R) = _
        rw [hr', mulVec_add, hBC, hK]; simp)) }
  have e : (ι → R) ≃ₗ[R] K := LinearEquiv.ofFinrankEq _ _ (by
    have := e0.finrank_eq; simp at this ⊢; omega)
  refine ⟨LinearMap.toMatrix' (K.subtype ∘ₗ e.toLinearMap), C, LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ r), hC,
    ?_, ?_, ?_⟩ <;> refine ext_iff_mulVec.2 fun v => ?_ <;>
    simp only [add_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  · simp [hK]
  · simp [hr]
  · simp [hr']

namespace IsKer

variable {B : Matrix m n R} {N : Matrix n ι R}

theorem map (h : IsKer B N) (f : R →+* R') : IsKer (B.map f) (N.map f) := by
  obtain ⟨C, D, h1, h2, h3, h4⟩ := h
  refine ⟨C.map f, D.map f, ?_⟩
  simp only [← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h1, h2, h3, h4]
  simp

theorem surjective (h : IsKer B N) : Function.Surjective B.mulVec := by
  obtain ⟨C, D, h1, -⟩ := h
  exact fun v => ⟨C *ᵥ v, by simp [h1]⟩

theorem eq_zero (h : IsKer B N) {v : ι → R} (hv : N *ᵥ v = 0) : v = 0 := by
  obtain ⟨C, D, -, -, h3, -⟩ := h
  simpa [h3] using congrArg (D *ᵥ ·) hv

theorem ker_iff (h : IsKer B N) (v : n → R) : B *ᵥ v = 0 ↔ ∃ u, N *ᵥ u = v := by
  obtain ⟨C, D, -, h2, -, h4⟩ := h
  refine ⟨fun hv => ⟨D *ᵥ v, ?_⟩, by rintro ⟨u, rfl⟩; simp [h2]⟩
  simpa only [add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add, one_mulVec] using congrArg (· *ᵥ v) h4

theorem det {B : Matrix m (m ⊕ ι) R} {N : Matrix (m ⊕ ι) ι R} (h : IsKer B N) :
    ∃ u : Rˣ, ∀ A : Matrix ι (m ⊕ ι) R, (fromRows B A).det = u * (A * N).det := by
  obtain ⟨C, D, h1, h2, -, h4⟩ := h
  obtain ⟨u, hu⟩ := isUnit_det_of_right_inverse (A := fromCols C N) (B := fromRows B D)
    (by rw [fromCols_mul_fromRows, h4])
  refine ⟨u⁻¹, fun A => ?_⟩
  rw [Units.eq_inv_mul_iff_mul_eq, mul_comm, hu, ← det_mul, fromRows_mul_fromCols, h1, h2]
  simp

theorem left_inv (h : IsKer B N) (π : R →+* k) [IsLocalHom π] (A : Matrix κ n R)
    (hA : ∀ v, B.map π *ᵥ v = 0 → A.map π *ᵥ v = 0 → v = 0) : ∃ D : Matrix ι κ R, D * (A * N) = 1 :=
  exists_left_inv π _ fun v hv => (h.map π).eq_zero
    (hA _ (((h.map π).ker_iff _).2 ⟨v, rfl⟩) (by rwa [mulVec_mulVec, ← Matrix.map_mul]))

end IsKer

end ArtinSoluble.KernelFrame
