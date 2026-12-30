import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_div_eq_primitiveRoot_pow {E K : Type} [Field E] [Field K] [Algebra E K]
    (F : IntermediateField E K) {N : ℕ} [NeZero N] {ω : E} (hω : IsPrimitiveRoot ω N)
    {y : K} (hy : y ≠ 0) (hyF : y ^ N ∈ F) (σ : K ≃ₐ[E] K) (hσ : σ ∈ F.fixingSubgroup) :
    ∃ k : ℕ, σ y / y = algebraMap E K ω ^ k := by
  have hω' : IsPrimitiveRoot (algebraMap E K ω) N :=
    hω.map_of_injective (algebraMap E K).injective
  have hfix : σ (y ^ N) = y ^ N := (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ _ hyF
  have hpow : (σ y / y) ^ N = 1 := by
    rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ hy)]
  obtain ⟨k, -, hk⟩ := hω'.eq_pow_of_pow_eq_one hpow
  exact ⟨k, hk.symm⟩

def kummerCharacterHom {E K : Type} [Field E] [Field K] [Algebra E K]
    (F : IntermediateField E K) {N : ℕ} [NeZero N] {ω : E} (hω : IsPrimitiveRoot ω N)
    {y : K} (hy : y ≠ 0) (hyF : y ^ N ∈ F) : F.fixingSubgroup →* Kˣ where
  toFun σ := Units.mk0 ((σ : K ≃ₐ[E] K) y / y) (div_ne_zero ((_root_.map_ne_zero _).mpr hy) hy)
  map_one' := by ext; simp [div_self hy]
  map_mul' σ τ := by
    ext
    obtain ⟨k, hk⟩ := exists_div_eq_primitiveRoot_pow F hω hy hyF τ τ.2
    have : (τ : K ≃ₐ[E] K) y = algebraMap E K ω ^ k * y := by rw [← hk, div_mul_cancel₀ _ hy]
    simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, Units.val_mul, Units.val_mk0]
    rw [this, map_mul, map_pow, AlgEquiv.commutes]
    field_simp

theorem galois_exists_subgroup_index_gt_moving_root {E K : Type} [Field E] [Field K] [Algebra E K] [FiniteDimensional E K]
    [IsGalois E K] (F : IntermediateField E K) (l b m d : ℕ) (hl : l.Prime) {ω : E}
    (hω : IsPrimitiveRoot ω (l ^ b)) {y : K} (hy : y ≠ 0) (hyF : y ^ (l ^ b) ∈ F)
    (hnp : ∀ v ∈ F, v ^ (l ^ m) ≠ y ^ (l ^ b)) (hd : d < l ^ (b - m)) :
    ∃ H : Subgroup F.fixingSubgroup, d < H.index ∧
      ∀ σ : F.fixingSubgroup, σ ∉ H → (σ : K ≃ₐ[E] K) y ≠ y := by
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  set χ := kummerCharacterHom F hω hy hyF with hχ
  refine ⟨χ.ker, ?_, ?_⟩
  · rw [Subgroup.index_ker]
    have hω' : IsPrimitiveRoot (algebraMap E K ω) (l ^ b) :=
      hω.map_of_injective (algebraMap E K).injective
    have hle : χ.range ≤ rootsOfUnity (l ^ b) K := by
      rintro _ ⟨σ, rfl⟩
      rw [mem_rootsOfUnity]
      obtain ⟨k, hk⟩ := exists_div_eq_primitiveRoot_pow F hω hy hyF σ σ.2
      ext
      simp only [hχ, kummerCharacterHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
        Units.val_mk0, Units.val_one]
      rw [hk, ← pow_mul, mul_comm, pow_mul, hω'.pow_eq_one, one_pow]
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hω'.card_rootsOfUnity] at hdvd
    obtain ⟨j, hjb, hj⟩ := (Nat.dvd_prime_pow hl).mp hdvd
    by_contra hcon
    push Not at hcon
    have hyn : y ^ (l ^ j) ∈ F := by
      rw [← IsGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have h1 : (⟨χ ⟨σ, hσ⟩, ⟨_, rfl⟩⟩ : χ.range) ^ Nat.card χ.range = 1 := pow_card_eq_one'
      rw [hj] at h1
      have h2 := congrArg (fun u : χ.range => ((u : Kˣ) : K)) h1
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one,
        hχ, kummerCharacterHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] at h2
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy)] at h2
      rw [map_pow]
      exact h2
    have hjlt : j < b - m := (Nat.pow_lt_pow_iff_right hl.one_lt).mp (by omega)
    apply hnp ((y ^ (l ^ j)) ^ (l ^ (b - m - j))) (pow_mem hyn _)
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 2
    omega
  · intro σ hσ heq
    apply hσ
    rw [MonoidHom.mem_ker]
    ext
    simp [hχ, kummerCharacterHom, heq, div_self hy]

end G
end PadicSections
