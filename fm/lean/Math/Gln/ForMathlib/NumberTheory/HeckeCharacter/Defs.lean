import Gln.ForMathlib.NumberTheory.NumberField.Ideals

noncomputable section
namespace HeckeCharacter
open Complex NumberField Filter AlgebraicNumberTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

structure IsHeckeCharacter (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) : Prop where
  zero : ∀ I, ¬ IsCoprime I m → ψ I = 0
  principal : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m → ψ (Ideal.span {a}) = inf (a : K)

example : IsHeckeCharacter (⊤ : Ideal (𝓞 K)) (fun _ => 1) 1 :=
  ⟨fun I h => (h (isCoprime_ideal_top I)).elim,
    fun _ ha _ => MonoidWithZeroHom.one_apply_of_ne_zero (by simpa using ha)⟩

def normCoeff (ψ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, ψ I

def level (m : Ideal (𝓞 K)) : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm m

section

open Polynomial

def eulerPolynomial (ψ : Ideal (𝓞 K) →*₀ ℂ) (p : ℕ) : ℂ[X] :=
  ∏ᶠ P ∈ {P : Ideal (𝓞 K) | P.IsPrime ∧ (p : 𝓞 K) ∈ P},
    (1 - C (ψ P) * X ^ Nat.log p (Ideal.absNorm P))

end

structure IsMulOffZero (inf : K → ℂ) : Prop where
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → inf (x * y) = inf x * inf y
  ne : ∀ x, x ≠ 0 → inf x ≠ 0

section
variable {inf : K → ℂ}

theorem IsMulOffZero.map_one (hi : IsMulOffZero inf) : inf 1 = 1 := by
  have h := hi.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact (mul_right_cancel₀ (hi.ne 1 one_ne_zero) ((one_mul (inf 1)).trans h)).symm

end

theorem level_pos (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : 0 < level m := by
  exact Nat.mul_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero K))
    (Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hm))

theorem natCast_level_mem (m : Ideal (𝓞 K)) : ((level m : ℕ) : 𝓞 K) ∈ m := by
  rw [level, Nat.cast_mul]
  exact m.mul_mem_left _ (Ideal.absNorm_mem m)

lemma normCoeff_eq_sum (ψ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : normCoeff ψ n = ∑ I ∈ idealsOfNorm K n, ψ I := by
  rw [normCoeff, finsum_mem_eq_finite_toFinset_sum]
  rfl

lemma normCoeff_one (ψ : Ideal (𝓞 K) →*₀ ℂ) : normCoeff ψ 1 = 1 := by
  have h : idealsOfNorm K 1 = {1} := by
    ext I
    simp [Ideal.absNorm_eq_one_iff, Ideal.one_eq_top]
  rw [normCoeff_eq_sum, h, Finset.sum_singleton, map_one]

lemma normCoeff_zero (ψ : Ideal (𝓞 K) →*₀ ℂ) : normCoeff ψ 0 = 0 := by
  have h : idealsOfNorm K 0 = {0} := by
    ext I
    simp [Ideal.absNorm_eq_zero_iff]
  rw [normCoeff_eq_sum, h, Finset.sum_singleton, map_zero]

lemma sum_image_mul_idealsOfNorm (ψ : Ideal (𝓞 K) →*₀ ℂ) {P : Ideal (𝓞 K)} (hP : P ≠ 0) (n : ℕ) :
    ∑ I ∈ (idealsOfNorm K n).image (P * ·), ψ I = ψ P * normCoeff ψ n := by
  rw [Finset.sum_image (mul_right_injective₀ hP).injOn, normCoeff_eq_sum, Finset.mul_sum]
  simp

theorem hasSum_normCoeff_mul {ψ : Ideal (𝓞 K) →*₀ ℂ} {g : ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun I => ψ I * g (Ideal.absNorm I)) S) : HasSum (fun n => normCoeff ψ n * g n) S := by
  refine (h.tsum_fiberwise Ideal.absNorm).congr_fun fun n => ?_
  rw [show Ideal.absNorm ⁻¹' ({n} : Set ℕ) = ↑(idealsOfNorm K n) by ext I; simp,
    Finset.tsum_subtype' _ fun I => ψ I * g (Ideal.absNorm I), normCoeff_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun I hI => by rw [mem_idealsOfNorm.1 hI]

theorem exists_norm_normCoeff_le (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ I, ‖ψ I‖ ≤ 1) : ∃ C : ℝ, ∀ n : ℕ, ‖normCoeff ψ n‖ ≤ C * n := by
  obtain ⟨C, hC⟩ :=
    ((NumberField.Ideal.tendsto_norm_le_div_atTop K).comp tendsto_natCast_atTop_atTop).bddAbove_range
  refine ⟨C, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normCoeff_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_trans ?_ ((div_le_iff₀ hn').mp (hC ⟨n, rfl⟩))
  calc ‖normCoeff ψ n‖ ≤ ∑ I ∈ idealsOfNorm K n, ‖ψ I‖ := by
        rw [normCoeff_eq_sum]; exact norm_sum_le _ _
    _ ≤ ((idealsOfNorm K n).card : ℝ) := by
        simpa using Finset.sum_le_card_nsmul _ _ 1 fun I _ => h I
    _ ≤ _ := by
        norm_cast
        rw [← Set.coe_ofPred, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun I hI => (mem_idealsOfNorm.mp hI).le)
          (Ideal.finite_setOfPred_absNorm_le n)

def IsDefinedMod (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) (f : Ideal (𝓞 K)) : Prop :=
  ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) m → a - 1 ∈ f → ψ (Ideal.span {a}) = inf (a : K)

def IsConductor (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∀ m' : Ideal (𝓞 K), m ≤ m' → IsDefinedMod m inf ψ m' → m' = m

def conjChar (ψ : Ideal (𝓞 K) →*₀ ℂ) : Ideal (𝓞 K) →*₀ ℂ := (starRingEnd ℂ).toMonoidWithZeroHom.comp ψ

def IsTrivialChar (ψ : Ideal (𝓞 K) →*₀ ℂ) : Prop := ∀ J : Ideal (𝓞 K), J ≠ ⊥ → ψ J = 1

theorem isTrivialChar_iff_eq_one {ψ : Ideal (𝓞 K) →*₀ ℂ} : IsTrivialChar ψ ↔ ψ = 1 := by
  refine ⟨fun h => MonoidWithZeroHom.ext fun J => ?_,
    fun h J hJ => h ▸ MonoidWithZeroHom.one_apply_of_ne_zero hJ⟩
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [map_zero, map_zero]
  · rw [h J hJ, MonoidWithZeroHom.one_apply_of_ne_zero hJ]

def normTwist {K : Type} [Field K] [NumberField K] (Ψ : Ideal (𝓞 K) →*₀ ℂ) (χ : ℕ →* ℂ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun J := Ψ J * χ (Ideal.absNorm J)
  map_zero' := by rw [map_zero, zero_mul]
  map_one' := by rw [map_one, map_one, map_one, mul_one]
  map_mul' a b := by simp only [map_mul]; ring

end HeckeCharacter
