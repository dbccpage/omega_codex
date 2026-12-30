import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.TopCoefficient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]
variable (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
variable (hB : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))

theorem natCast_pow_char (m : ℕ) : ((m : ℕ) : C.F) ^ p = (m : C.F) := by
  have e := ZMod.pow_card (m : ZMod p)
  have e2 := congrArg (ZMod.castHom (dvd_refl p) C.F) e
  rwa [map_pow, map_natCast] at e2

theorem dr_pow_char_mul (b x : C.F) : Δ.dr (b ^ p * x) = b ^ p * Δ.dr x :=
  iterate_dr_pow_char_mul Δ p 1 b x

include hA hB in
theorem cartier_eq_zero_iff_exact : ∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f := by
  intro h
  constructor
  · intro h0
    have hs := cartier_pow_eq_neg_iterate Δ p hA hB h
    rw [h0, zero_pow hp.out.ne_zero] at hs
    obtain ⟨a, rfl, -⟩ := hB Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) h
    rw [iterate_dr_pred_char_sum_pow_mul_pow, neg_neg] at hs
    have hl : a (LastIndexPrime p) = 0 := pow_eq_zero_iff hp.out.ne_zero |>.1 hs.symm
    refine ⟨∑ i, (a i * (((i : ℕ) + 1 : ℕ) : C.F)⁻¹) ^ p * Δ.t₀ ^ ((i : ℕ) + 1), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dr_pow_char_mul, Derivation.leibniz_pow, Δ.h₁, Nat.add_sub_cancel, smul_eq_mul,
      nsmul_eq_mul, mul_one, mul_pow, inv_pow, natCast_pow_char]
    by_cases hc : (((i : ℕ) + 1 : ℕ) : C.F) = 0
    · have hd : p ∣ (i : ℕ) + 1 := (CharP.cast_eq_zero_iff C.F p _).1 hc
      have hi : i = LastIndexPrime p := by
        apply Fin.ext
        have := Nat.le_of_dvd (by omega) hd
        have := i.2
        change (i : ℕ) = p - 1
        omega
      rw [hi, hl]; simp [hp.out.ne_zero]
    · field_simp
  · rintro ⟨f, rfl⟩
    apply cartier_eq_of_pow_eq_neg_iterate_deriv Δ p hA hB
    rw [← Function.iterate_succ_apply, show (p - 1).succ = p by have := hp.out.one_lt; omega,
      iterate_dr_char_eq_zero Δ p hB, neg_zero, zero_pow hp.out.ne_zero]

theorem deriv_restrictScalars_int_apply (x : C.F) : (Δ.dr.restrictScalars ℤ) x = Δ.dr x := rfl

theorem iterate_restrictScalars_derivation (n : ℕ) (x : C.F) :
    (⇑(Δ.dr.restrictScalars ℤ))^[n] x = (⇑Δ.dr)^[n] x := rfl

theorem mul_twistedIterateOne_dl_eq_iterate_dr {f : C.F} (hf : f ≠ 0) (n : ℕ) :
    f * TwistedIterateOne (Δ.dr.restrictScalars ℤ) (Δ.dl f) n = (⇑Δ.dr)^[n] f := by
  have hu : f * Δ.dl f = Δ.dr f := by unfold CoordinateDerivation₂.dl; field_simp
  induction n with
  | zero => rw [twistedIterateOne_zero, mul_one]; rfl
  | succ n ih =>
    rw [twistedIterateOne_succ, Function.iterate_succ_apply', ← ih, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, deriv_restrictScalars_int_apply, ← hu]
    ring

include hA hB in
theorem cartier_fixed_iff_logarithmic : ∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f := by
  intro h
  constructor
  · intro hh
    have hs := cartier_pow_eq_neg_iterate Δ p hA hB h
    rw [hh] at hs
    set D := Δ.dr.restrictScalars ℤ
    have hy := twistedIterateOne_p D (-h) p
    rw [iterate_restrictScalars_derivation, iterate_dr_neg, ← hs, neg_pow, neg_one_pow_char] at hy
    have hy0 : TwistedIterateOne D (-h) p = 0 := by rw [hy]; ring
    obtain ⟨n, hn, hn1⟩ : ∃ n, TwistedIterateOne D (-h) n ≠ 0 ∧ TwistedIterateOne D (-h) (n + 1) = 0 := by
      by_contra H
      push_neg at H
      have : ∀ n, TwistedIterateOne D (-h) n ≠ 0 := by
        intro n
        induction n with
        | zero => rw [twistedIterateOne_zero]; exact one_ne_zero
        | succ n ih => exact H n ih
      exact this p hy0
    refine ⟨_, hn, ?_⟩
    rw [twistedIterateOne_succ, deriv_restrictScalars_int_apply] at hn1
    unfold CoordinateDerivation₂.dl
    rw [eq_div_iff hn]
    linear_combination -hn1
  · rintro ⟨f, hf, rfl⟩
    apply cartier_eq_of_pow_eq_neg_iterate_deriv Δ p hA hB
    have h1 := mul_twistedIterateOne_dl_eq_iterate_dr Δ hf p
    rw [iterate_dr_char_eq_zero Δ p hB, twistedIterateOne_p, iterate_restrictScalars_derivation] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hf
    linear_combination h2

end PadicSections.G.Mv
