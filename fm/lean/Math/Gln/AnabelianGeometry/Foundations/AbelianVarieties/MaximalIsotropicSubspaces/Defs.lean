import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.Duality

noncomputable section

open Classical Matrix

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem pow_dvd_appr_iff_norm_le {l : ℕ} [Fact l.Prime] (t : ℤ_[l]) (j : ℕ) :
    l ^ j ∣ t.appr j ↔ ‖t‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  have hs : ‖t - (t.appr j : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec j t)
  have key : ‖((t.appr j : ℕ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) ↔ l ^ j ∣ t.appr j := by
    have h := @PadicInt.norm_int_le_pow_iff_dvd l _ (t.appr j : ℤ) j
    rw [Int.cast_natCast] at h
    rw [h, ← Int.natCast_pow, Int.natCast_dvd_natCast]
  rw [← key]
  constructor
  · intro h
    have e : t = (t - (t.appr j : ℤ_[l])) + (t.appr j : ℤ_[l]) := by ring
    rw [e]; exact (PadicInt.nonarchimedean _ _).trans (max_le hs h)
  · intro h
    have e : ((t.appr j : ℕ) : ℤ_[l]) = t + -(t - (t.appr j : ℤ_[l])) := by ring
    rw [e]; refine (PadicInt.nonarchimedean _ _).trans (max_le h ?_); rwa [norm_neg]

theorem padicInt_coe_dotProduct_mulVec {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (Ψ : Matrix n n ℤ_[l])
    (x y : n → ℤ_[l]) : ((x ⬝ᵥ Ψ *ᵥ y : ℤ_[l]) : ℚ_[l]) =
      (fun i => (x i : ℚ_[l])) ⬝ᵥ Ψq Ψ *ᵥ (fun i => (y i : ℚ_[l])) := by
  have e2 : ((x ⬝ᵥ Ψ *ᵥ y : ℤ_[l]) : ℚ_[l]) =
      (PadicInt.Coe.ringHom : ℤ_[l] →+* ℚ_[l]) (x ⬝ᵥ Ψ *ᵥ y) := rfl
  rw [e2, RingHom.map_dotProduct]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [RingHom.map_mulVec]
  rfl

theorem map_prime_pow_smul_thetaQuotient {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (j : ℕ) (v : n → ℚ_[l]) :
    ι ((l : ℚ_[l]) ^ j • v) = (l ^ j) • ι v := by
  have e : ((l : ℚ_[l]) ^ j • v) = (l ^ j : ℕ) • v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l], Nat.cast_pow]
  rw [e, map_nsmul]

theorem norm_pow_smul_le_one_of_mem_torsion {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (hι : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (j : ℕ) {A : T.M}
    (hA : A ∈ T.TorsionPreimageSubgroup (l ^ j)) {x : n → ℚ_[l]} (hx : ι x = cl T A) :
    ∀ i, ‖((l : ℚ_[l]) ^ j • x) i‖ ≤ 1 := by
  rw [← hι, map_prime_pow_smul_thetaQuotient, hx, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact hA

theorem pairing_eq_one_iff_norm_le_one {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] {ζ : ℕ → Ω}
    {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {Ψ : Matrix n n ℤ_[l]} (hTl : IsTorsionBasisWithWeilPairing l T ζ ι Ψ) (hζ : IsCompatibleRootsOfUnity₄ l ζ) (j : ℕ)
    {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup (l ^ j)) (hB : B ∈ T.TorsionPreimageSubgroup (l ^ j)) {x y : n → ℚ_[l]}
    (hx : ι x = cl T A) (hy : ι y = cl T B) :
    T.ee (l ^ j) A B = 1 ↔ ‖(l : ℚ_[l]) ^ j * (x ⬝ᵥ Ψq Ψ *ᵥ y)‖ ≤ 1 := by
  have hxi := norm_pow_smul_le_one_of_mem_torsion ι hTl.1 j hA hx
  have hyi := norm_pow_smul_le_one_of_mem_torsion ι hTl.1 j hB hy
  let x' : n → ℤ_[l] := fun i => ⟨((l : ℚ_[l]) ^ j • x) i, hxi i⟩
  let y' : n → ℤ_[l] := fun i => ⟨((l : ℚ_[l]) ^ j • y) i, hyi i⟩
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have ex : ((l ^ j : ℚ_[l])⁻¹ • fun i => (x' i : ℚ_[l])) = x := by
    funext i
    simp only [x', Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl0), one_mul]
  have ey : ((l ^ j : ℚ_[l])⁻¹ • fun i => (y' i : ℚ_[l])) = y := by
    funext i
    simp only [y', Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl0), one_mul]
  have he := hTl.2.2.2.2 j x' y' A B (by rw [ex]; exact hx) (by rw [ey]; exact hy)
  rw [he, (hζ j).1.pow_eq_one_iff_dvd, pow_dvd_appr_iff_norm_le, PadicInt.norm_def, padicInt_coe_dotProduct_mulVec]
  have e3 : (fun i => (x' i : ℚ_[l])) = (l : ℚ_[l]) ^ j • x := rfl
  have e4 : (fun i => (y' i : ℚ_[l])) = (l : ℚ_[l]) ^ j • y := rfl
  rw [e3, e4, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    norm_mul ((l : ℚ_[l]) ^ j), Padic.norm_p_pow]
  have hpos : (0 : ℝ) < (l : ℝ) ^ (-(j : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  exact mul_le_iff_le_one_right hpos

def torsionLevelSubgroup {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (W : Submodule ℚ_[l] (n → ℚ_[l])) (m : ℕ) : AddSubgroup T.M where
  carrier := {A | A ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) ∧ ∃ x ∈ W, ι x = cl T A}
  add_mem' := by
    rintro a b ⟨ha, x, hx, hxa⟩ ⟨hb, y, hy, hyb⟩
    exact ⟨(T.TorsionPreimageSubgroup _).add_mem ha hb, x + y, W.add_mem hx hy, by
      rw [map_add, hxa, hyb]; rfl⟩
  zero_mem' := ⟨(T.TorsionPreimageSubgroup _).zero_mem, 0, W.zero_mem, by rw [map_zero]; rfl⟩
  neg_mem' := by
    rintro a ⟨ha, x, hx, hxa⟩
    exact ⟨(T.TorsionPreimageSubgroup _).neg_mem ha, -x, W.neg_mem hx, by rw [map_neg, hxa]; rfl⟩

theorem mem_torsionLevelSubgroup_iff {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (W : Submodule ℚ_[l] (n → ℚ_[l])) (m : ℕ) (A : T.M) :
    A ∈ torsionLevelSubgroup ι W m ↔ A ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) ∧ ∃ x ∈ W, ι x = cl T A := Iff.rfl

end PadicSections.G.ZarhinThetaJacobians
