import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RadicalExtension

namespace PadicSections
namespace G

open Polynomial IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_algEquiv_radical_eq_root_pow_mul {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {y : K}
    (hy0 : y ≠ 0) (hyn : ∃ a : F, y ^ n = algebraMap F K a) (σ : K ≃ₐ[F] K) :
    ∃ i : ℕ, σ y = algebraMap F K ζ ^ i * y := by
  obtain ⟨a, ha⟩ := hyn
  refine exists_eq_primitiveRoot_pow_mul_of_pow_eq (hζ.map_of_injective (algebraMap F K).injective) hy0 ?_
  rw [← map_pow, ha, AlgEquiv.commutes]

noncomputable def radicalAutKummerCharacter {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {y : K}
    (hy0 : y ≠ 0) (hyn : ∃ a : F, y ^ n = algebraMap F K a) :
    (K ≃ₐ[F] K) →* Multiplicative (ZMod n) where
  toFun σ := Multiplicative.ofAdd ((exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn σ).choose : ZMod n)
  map_one' := by
    have e := (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn 1).choose_spec
    have e' : algebraMap F K ζ ^ (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn 1).choose = algebraMap F K ζ ^ 0 := by
      generalize (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn 1).choose = i at e ⊢
      rw [pow_zero]
      exact (mul_eq_right₀ hy0).mp e.symm
    rw [primitiveRoot_pow_eq_pow_iff_zmod (hζ.map_of_injective (algebraMap F K).injective)] at e'
    rw [e']; simp
  map_mul' a b := by
    have ea := (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn a).choose_spec
    have eb := (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn b).choose_spec
    have eab := (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn (a * b)).choose_spec
    have e' : algebraMap F K ζ ^ (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn (a * b)).choose =
        algebraMap F K ζ ^ ((exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn a).choose +
          (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn b).choose) := by
      generalize (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn a).choose = ia at ea ⊢
      generalize (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn b).choose = ib at eb ⊢
      generalize (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn (a * b)).choose = iab at eab ⊢
      apply mul_right_cancel₀ hy0
      rw [← eab, AlgEquiv.mul_apply, eb, map_mul, map_pow, AlgEquiv.commutes, ea, pow_add]
      ring
    rw [primitiveRoot_pow_eq_pow_iff_zmod (hζ.map_of_injective (algebraMap F K).injective)] at e'
    rw [e']; simp [ofAdd_add]

theorem radicalAutKummerCharacter_inj {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {y : K}
    (hy0 : y ≠ 0) (hyn : ∃ a : F, y ^ n = algebraMap F K a) (htop : adjoin F {y} = ⊤) :
    Function.Injective (radicalAutKummerCharacter hζ hy0 hyn) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have e := (exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn σ).choose_spec
  have h0 : ((exists_algEquiv_radical_eq_root_pow_mul hζ hy0 hyn σ).choose : ZMod n) = ((0 : ℕ) : ZMod n) := by
    simpa [radicalAutKummerCharacter] using hσ
  rw [← primitiveRoot_pow_eq_pow_iff_zmod (hζ.map_of_injective (algebraMap F K).injective), pow_zero] at h0
  have hfix : σ y = y := by rw [e, h0, one_mul]
  ext x
  have hx : x ∈ adjoin F ({y} : Set K) := by rw [htop]; trivial
  exact algEquiv_apply_eq_of_mem_adjoin_fixed σ {y} (by rintro _ rfl; exact hfix) x hx

theorem card_aut_radicalExtension_dvd {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {y : K}
    (hy0 : y ≠ 0) (hyn : ∃ a : F, y ^ n = algebraMap F K a) (htop : adjoin F {y} = ⊤) :
    Nat.card (K ≃ₐ[F] K) ∣ n := by
  have hinj := radicalAutKummerCharacter_inj hζ hy0 hyn htop
  rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
  have h := Subgroup.card_subgroup_dvd_card (radicalAutKummerCharacter hζ hy0 hyn).range
  rwa [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), Nat.card_zmod] at h

end G
end PadicSections
