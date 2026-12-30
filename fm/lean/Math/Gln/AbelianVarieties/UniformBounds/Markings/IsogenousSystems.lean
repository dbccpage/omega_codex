import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.IsogenousMarking
open Matrix
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem intCastMatrix_nsmul_one₂ {R : Type} [Ring R] (δ : ℕ) : zc R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [zc, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem cancel (zh : CoherentResidueProperties) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n ProfiniteIntegerRing}
    (h : (δ : ProfiniteIntegerRing) • A = (δ : ProfiniteIntegerRing) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : ProfiniteIntegerRing) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (zh.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem comm {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • zc ℚ T') * zc ℚ T = 1 := by
    rw [Matrix.smul_mul, ← intCastMatrix_mul₃, h, intCastMatrix_nsmul_one₂, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← intCastMatrix_mul₃] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change zc ℚ (T * T') = zc ℚ (δ • 1)
  rw [intCastMatrix_nsmul_one₂]
  calc zc ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • zc ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : zc R T * B = A * zc R T) :
    (δ : R) • (B * zc R T') = (δ : R) • (zc R T' * A) := by
  calc (δ : R) • (B * zc R T') = zc R (T' * T) * B * zc R T' := by
        rw [h1, intCastMatrix_nsmul_one₂]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = zc R T' * A * zc R (T * T') := by
        rw [intCastMatrix_mul₃, intCastMatrix_mul₃, Matrix.mul_assoc (zc R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (zc R T' * A) := by rw [h2, intCastMatrix_nsmul_one₂, Matrix.mul_smul, Matrix.mul_one]

theorem isog (zh : CoherentResidueProperties) (k : Fld) (L : Sys (FixingAutomorphisms k) ι) (L' : Sys (FixingAutomorphisms k) κ) (hi : Isog L' L) (hm : IsMarkedOver k L) :
    IsMarkedOver k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have hT2 : zc ℝ T * L'.j = L.j * zc ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (FixingAutomorphisms k)), zc ProfiniteIntegerRing T * L'.ρ s = L.ρ s * zc ProfiniteIntegerRing T := hT
  have hTT := comm hc hδ hT'
  have hj' : zc ℝ T' * L.j = L'.j * zc ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' hTT hT2.1)).symm
  have hρ' : ∀ s, zc ProfiniteIntegerRing T' * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing T' := fun s =>
    (cancel zh hδ (move hT' hTT (hT2.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, hJ, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : zc ℚ T * zc ℚ T' = (δ : ℚ) • 1 := by rw [← intCastMatrix_mul₃, hTT, intCastMatrix_nsmul_one₂]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((zc ℚ T)ᵀ * E * zc ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [intCastMatrix_mul₃, transpose_mul]
    calc (zc ℚ (φ i))ᵀ * (zc ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((zc ℚ T)ᵀ * E * zc ℚ T)) * (zc ℚ T' * zc ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((zc ℚ (φ i))ᵀ * (zc ℚ T * zc ℚ T')ᵀ * E * (zc ℚ T * zc ℚ T') * zc ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [intCastMatrix_mul₃, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [intCastMatrix_mul₃, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, hρ', Matrix.mul_assoc]⟩

end AbelianUniformBounds.P.IsogenousMarking
