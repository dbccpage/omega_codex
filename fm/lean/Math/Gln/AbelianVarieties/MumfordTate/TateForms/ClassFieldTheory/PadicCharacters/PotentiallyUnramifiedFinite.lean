import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.HilbertTheorem94.ClassNumberBound
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.TameInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlacesAndInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.TameInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.ClassNumberExponent

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem isTotallyComplex_of_I_mem_subfield (F₁ : IntermediateField ℚ ℂ) [NumberField F₁] (hI : I ∈ F₁) :
    NumberField.IsTotallyComplex F₁ := by
  refine ⟨fun v => ?_⟩
  rw [NumberField.InfinitePlace.isComplex_iff]
  intro hreal
  rw [NumberField.ComplexEmbedding.isReal_iff] at hreal
  have hi2 : (⟨I, hI⟩ : F₁) ^ 2 = -1 := Subtype.ext (by simp [Complex.I_sq])
  have h1 : v.embedding ⟨I, hI⟩ ^ 2 = -1 := by
    rw [← map_pow, hi2, map_neg, map_one]
  have h2 : (v.embedding ⟨I, hI⟩).im = 0 := by
    have := RingHom.congr_fun hreal ⟨I, hI⟩
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at this
    exact Complex.conj_eq_iff_im.1 this
  have h3 := congrArg Complex.re h1
  simp only [sq, Complex.mul_re, h2, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at h3
  nlinarith [mul_self_nonneg (v.embedding ⟨I, hI⟩).re]

theorem char_finite' {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] {p : ℕ} [Fact p.Prime]
    (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) (hc : Cont c)
    (h : ∀ ι : Qb →+* PadicAlgCl p, ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
      ∀ γ, Opn F' γ → Inert ι γ.toRingEquiv → c γ = 1) :
    ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧ ∀ γ, Opn F' γ → c γ = 1 := by
  classical
  obtain ⟨F₀, hF₀, h₀⟩ := hc 2
  have hIi : IsIntegral ℚ I :=
    ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by simp⟩
  haveI : FiniteDimensional ℚ F₀ := hF₀
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {I}) :=
    IntermediateField.adjoin.finiteDimensional hIi
  set F₁ : IntermediateField ℚ ℂ := F ⊔ F₀ ⊔ IntermediateField.adjoin ℚ {I} with hF₁
  haveI hF₁fin : FiniteDimensional ℚ F₁ := by rw [hF₁]; infer_instance
  haveI : NumberField F₁ := ⟨⟩
  have hFF₁ : F ≤ F₁ := le_sup_left.trans le_sup_left
  have hF₀F₁ : F₀ ≤ F₁ := le_sup_right.trans le_sup_left
  have hIF₁ : I ∈ F₁ :=
    (le_sup_right : IntermediateField.adjoin ℚ {I} ≤ F₁) (IntermediateField.mem_adjoin_simple_self ℚ I)
  haveI : NumberField.IsTotallyComplex F₁ := isTotallyComplex_of_I_mem_subfield F₁ hIF₁
  have h2 : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → PadicInt.toZModPow 2 (c γ : ℤ_[p]) = 1 :=
    fun γ hγ => h₀ γ (fun z hz => hγ z (hF₀F₁ hz))
  have h1 : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → PadicInt.toZModPow 1 (c γ : ℤ_[p]) = 1 :=
    fun γ hγ => by
      rw [← PadicInt.zmod_cast_comp_toZModPow 1 2 (by norm_num), RingHom.comp_apply, h2 γ hγ,
        map_one]
  have hunit : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → ∀ k : ℕ, 0 < k →
      (c γ : ℤ_[p]) ^ k = 1 → c γ = 1 := fun γ hγ k hk hk1 =>
    Units.ext (padicInt_eq_one_of_pow_of_norm_lt_inv_prime k _ (norm_sub_one_lt_inv_of_toZModPow_two _ (h2 γ hγ)) hk hk1)
  have inert : ∀ (q : ℕ) [Fact q.Prime] (ι : Qb →+* PadicAlgCl q) (γ : ℂ ≃ₐ[F] ℂ),
      (∀ z ∈ F₁, γ z = z) → Inert ι γ.toRingEquiv → c γ = 1 := by
    intro q _ ι γ hγ hin
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨F', hF', hF'c⟩ := h ι
      haveI := hF'
      obtain ⟨k, hk, hfix⟩ := exists_pow_ringEquiv_fixes_field F' γ.toRingEquiv
      have hpowk : ∀ m : ℕ, (γ ^ m).toRingEquiv = γ.toRingEquiv ^ m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ, ← ih]; rfl
      have hc1 : c (γ ^ k) = 1 := by
        refine hF'c (γ ^ k) (fun z hz => ?_) (by rw [hpowk]; exact hin.pow k)
        have := hfix z hz
        rw [← hpowk] at this
        exact this
      rw [map_pow] at hc1
      exact hunit γ hγ k hk (by rw [← Units.val_pow_eq_pow_val, hc1, Units.val_one])
    · have hall : (c γ : ℤ_[p]) ^ (q ^ Module.finrank ℚ F₁).factorial = 1 :=
        PadicInt.ext_of_toZModPow.1 fun ν => by
          rw [toZModPow_char_tame_inertia_pow_factorial_eq_one c hc F₁ hFF₁ h1 q hqp ι γ hγ hin ν, map_one]
      exact hunit γ hγ _ (Nat.factorial_pos _) hall
  refine ⟨F₁, hF₁fin, fun γ hγ => ?_⟩
  have hpow : (c γ : ℤ_[p]) ^ (NumberField.classNumber F₁).factorial = 1 :=
    PadicInt.ext_of_toZModPow.1 fun ν => by
      rw [map_one, ← PadicInt.zmod_cast_comp_toZModPow ν (ν + 2) (by omega), RingHom.comp_apply,
        toZModPow_char_pow_classNumber_factorial_eq_one c hc F₁ hFF₁ h2 inert ν γ hγ, map_one]
  exact hunit γ hγ _ (Nat.factorial_pos _) hpow

end MumfordTateTateForms
