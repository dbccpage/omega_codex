import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix IsLocalRing

variable {R ι m : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

variable (m) in
structure Splitting (η ξ : ι → R) where
  incl : Matrix ι m R
  proj : Matrix m ι R
  retr : ι → R
  sect : ι → R
  proj_mul_incl : proj * incl = 1
  proj_mulVec : proj *ᵥ η = 0
  vecMul_incl : ξ ᵥ* incl = 0
  retr_dotProduct : retr ⬝ᵥ η = 1
  dotProduct_sect : ξ ⬝ᵥ sect = 1
  total : incl * proj + vecMulVec η retr + vecMulVec sect ξ = 1

namespace Splitting

variable {η ξ : ι → R}

theorem eq_add (S : Splitting m η ξ) {z : ι → R} (hz : ξ ⬝ᵥ z = 0) :
    z = S.incl *ᵥ S.proj *ᵥ z + (S.retr ⬝ᵥ z) • η := by
  simpa [add_mulVec, vecMulVec_mulVec, hz] using congr($S.total *ᵥ z).symm

theorem proj_mulVec_mulVec (S : Splitting m η ξ) {P : Matrix ι ι R} {a : R} (ha : P *ᵥ η = a • η)
    {z : ι → R} (hz : ξ ⬝ᵥ z = 0) : S.proj *ᵥ P *ᵥ z = (S.proj * P * S.incl) *ᵥ S.proj *ᵥ z := by
  conv_lhs => rw [S.eq_add hz]
  simp only [mulVec_add, mulVec_smul, ha, S.proj_mulVec, smul_zero, add_zero, ← mulVec_mulVec]

theorem trace_eq (S : Splitting m η ξ) {P : Matrix ι ι R} {a c : R} (ha : P *ᵥ η = a • η)
    (hc : ξ ᵥ* P = c • ξ) : (S.proj * P * S.incl).trace = P.trace - c - a := by
  have h := congr(($S.total * P).trace)
  rw [add_mul, add_mul, trace_add, trace_add, one_mul, ← trace_mul_cycle, vecMulVec_mul S.sect, hc,
    trace_mul_comm (vecMulVec _ _), mul_vecMulVec, ha, trace_vecMulVec, trace_vecMulVec,
    smul_dotProduct, dotProduct_smul, dotProduct_comm η, dotProduct_comm _ ξ, S.retr_dotProduct,
    S.dotProduct_sect, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

theorem exists_of_mul_eq_one (hcard : Fintype.card ι = Fintype.card m + 2) (h : ξ ⬝ᵥ η = 0)
    {r₀ s₀ : ι → R} (hr₀ : r₀ ⬝ᵥ η = 1) (hs₀ : ξ ⬝ᵥ s₀ = 1) {W : Matrix ι m R} {C : Matrix m ι R}
    (hCW : C * W = 1) (hC : C *ᵥ η = 0) (hW : ξ ᵥ* W = 0) :
    ∃ S : Splitting m η ξ, S.incl = W ∧ S.proj = C := by
  obtain ⟨s, hs, hCs⟩ : ∃ s, ξ ⬝ᵥ s = 1 ∧ C *ᵥ s = 0 := by
    refine ⟨s₀ - W *ᵥ C *ᵥ s₀, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_mulVec, hW, zero_dotProduct, sub_zero, hs₀]
    · rw [mulVec_sub, mulVec_mulVec _ C, hCW, one_mulVec, sub_self]
  obtain ⟨r, hr, hrW, hrs⟩ : ∃ r, r ⬝ᵥ η = 1 ∧ r ᵥ* W = 0 ∧ r ⬝ᵥ s = 0 := by
    refine ⟨r₀ - r₀ ᵥ* W ᵥ* C - (r₀ ⬝ᵥ s) • ξ, ?_, ?_, ?_⟩
    · simp [-vecMul_vecMul, ← dotProduct_mulVec _ C, hC, h, hr₀]
    · simp [sub_vecMul, smul_vecMul, Matrix.mul_assoc, hCW, hW]
    · simp [-vecMul_vecMul, ← dotProduct_mulVec _ C, hCs, hs]
  refine ⟨⟨W, C, r, s, hCW, hC, hW, hr, hs, ?_⟩, rfl, rfl⟩
  rw [vecMulVec_eq Unit, vecMulVec_eq Unit, ← fromCols_mul_fromRows, ← fromCols_mul_fromRows,
    mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hcard]))]
  ext ((i | i) | i) ((j | j) | j)
  · exact congr($hCW i j).trans (by simp [one_apply])
  exacts [congr($hC i), congr($hCs i), congr($hrW j), hr, hrs, congr($hW j), h, hs]

theorem exists_of_residue [IsLocalRing R] (hcard : Fintype.card ι = Fintype.card m + 2)
    (h : ξ ⬝ᵥ η = 0) (hη : residue R ∘ η ≠ 0) (hξ : residue R ∘ ξ ≠ 0)
    {W : Matrix ι m (ResidueField R)} {C : Matrix m ι (ResidueField R)} (hCW : C * W = 1)
    (hC : C *ᵥ (residue R ∘ η) = 0) (hW : (residue R ∘ ξ) ᵥ* W = 0) :
    ∃ S : Splitting m η ξ, S.incl.map (residue R) = W ∧ S.proj.map (residue R) = C := by
  have unimodular {x : ι → R} (hx : residue R ∘ x ≠ 0) : ∃ s, x ⬝ᵥ s = 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    obtain ⟨a, ha⟩ := ((residue_ne_zero_iff_isUnit _).1 hi).exists_right_inv
    exact ⟨Pi.single i a, by simpa⟩
  have lift {x s : ι → R} (hs : x ⬝ᵥ s = 1) {W : Matrix ι m (ResidueField R)}
      (hW : (residue R ∘ x) ᵥ* W = 0) : ∃ V : Matrix ι m R, x ᵥ* V = 0 ∧ V.map (residue R) = W := by
    obtain ⟨V, rfl⟩ : ∃ V : Matrix ι m R, V.map (residue R) = W :=
      residue_surjective.comp_left.comp_left W
    refine ⟨V - vecMulVec s (x ᵥ* V), by simp [vecMul_sub, vecMul_vecMulVec, hs], ?_⟩
    ext i j
    simp only [map_apply, Matrix.sub_apply, vecMulVec_apply, map_sub, map_mul, RingHom.map_vecMul, hW,
      Pi.zero_apply, mul_zero, sub_zero]
  obtain ⟨r, hr⟩ := unimodular hη
  obtain ⟨s, hs⟩ := unimodular hξ
  obtain ⟨V, hV, rfl⟩ := lift hs hW
  obtain ⟨D, hD, hDC⟩ := lift hr (W := Cᵀ) (by rwa [vecMul_transpose])
  obtain rfl : Dᵀ.map (residue R) = C := congr($hDCᵀ)
  rw [← Matrix.map_mul] at hCW
  have hinv : (Dᵀ * V)⁻¹ * (Dᵀ * V) = 1 := nonsing_inv_mul _ <| (residue_ne_zero_iff_isUnit _).1 <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hCW]
    simp
  obtain ⟨S, hS, hS'⟩ := exists_of_mul_eq_one hcard h ((dotProduct_comm ..).trans hr) hs
    ((Matrix.mul_assoc ..).trans hinv) (by rw [← mulVec_mulVec, mulVec_transpose, hD, mulVec_zero]) hV
  have hone := congr(($hinv).map (residue R))
  rw [Matrix.map_mul, hCW, mul_one] at hone
  exact ⟨S, by rw [hS], by simp [hS', hone]⟩

end Splitting

end MainClauses.AnabelianReciprocity.Tower.First
