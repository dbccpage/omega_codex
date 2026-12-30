import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.MatrixBinomial
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem choose_prime_pow_mul_cast_zmod (l : ℕ) [Fact l.Prime] (e d1 : ℕ) :
    ((Nat.choose (l ^ e * d1) (l ^ e) : ℕ) : ZMod l) = d1 := by
  rw [← coeff_X_add_one_pow (ZMod l) (l ^ e * d1) (l ^ e)]
  have h1 : ((X : (ZMod l)[X]) + 1) ^ (l ^ e) = X ^ (l ^ e) + 1 := by
    rw [add_pow_char_pow, one_pow]
  have h2 : ((X : (ZMod l)[X]) + 1) ^ (l ^ e * d1) = expand (ZMod l) (l ^ e) ((X + 1) ^ d1) := by
    rw [pow_mul, h1, map_pow, map_add, expand_X, map_one]
  have hp : 0 < l ^ e := pow_pos (Fact.out : l.Prime).pos e
  have h3 := coeff_expand_mul (R := ZMod l) hp ((X + 1) ^ d1) 1
  rw [one_mul] at h3
  rw [h2, h3, coeff_X_add_one_pow, Nat.choose_one_right]

theorem not_dvd_choose_prime_pow_mul (l : ℕ) [Fact l.Prime] (e d1 : ℕ) (h : ¬ l ∣ d1) :
    ¬ l ∣ Nat.choose (l ^ e * d1) (l ^ e) := by
  intro hd
  apply h
  have h1 := (CharP.cast_eq_zero_iff (ZMod l) l _).mpr hd
  rw [choose_prime_pow_mul_cast_zmod l e d1] at h1
  exact (CharP.cast_eq_zero_iff (ZMod l) l _).mp h1

theorem padicValNat_choose_prime_pow_succ (l : ℕ) [Fact l.Prime] (f : ℕ) :
    padicValNat l (Nat.choose (l ^ (f + 1)) (l ^ f)) = 1 := by
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hk : l ^ f ≤ l ^ (f + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [padicValNat_choose (b := f + 2) hk (by rw [Nat.log_pow hl]; omega)]
  rw [Finset.card_eq_one]
  refine ⟨f + 1, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra hne
    have hi : i ≤ f := by omega
    have d1 : l ^ i ∣ l ^ f := Nat.pow_dvd_pow l hi
    have d2 : l ^ i ∣ l ^ (f + 1) := Nat.pow_dvd_pow l (by omega)
    rw [Nat.mod_eq_zero_of_dvd d1, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub d2 d1)] at h3
    have : 0 < l ^ i := pow_pos (by omega) i
    omega
  · rintro rfl
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt : l ^ f < l ^ (f + 1) := Nat.pow_lt_pow_right hl (by omega)
    have hpos : 0 < l ^ f := pow_pos (by omega) f
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    omega

variable {l : ℕ} [Fact l.Prime]

theorem norm_choose_prime_pow_mul_eq_one (e d1 : ℕ) (h : ¬ l ∣ d1) :
    ‖((Nat.choose (l ^ e * d1) (l ^ e) : ℕ) : ℂ_[l])‖ = 1 := by
  have e1 : ((Nat.choose (l ^ e * d1) (l ^ e) : ℕ) : ℂ_[l]) = zc ((Nat.choose (l ^ e * d1) (l ^ e) : ℕ) : ℤ_[l]) := by
    simp [zc]
  rw [e1, tate_norm_zc₃, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (not_dvd_choose_prime_pow_mul l e d1 h)

theorem norm_choose_prime_pow_succ_eq_inv (f : ℕ) :
    ‖((Nat.choose (l ^ (f + 1)) (l ^ f) : ℕ) : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  set m := Nat.choose (l ^ (f + 1)) (l ^ f)
  have hm0 : m ≠ 0 := (Nat.choose_pos (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega))).ne'
  have hv := padicValNat_choose_prime_pow_succ l f
  obtain ⟨m', hm'⟩ : l ∣ m := by
    have := pow_padicValNat_dvd (p := l) (n := m); rwa [hv, pow_one] at this
  have hnd : ¬ l ∣ m' := by
    intro hd
    have := pow_succ_padicValNat_not_dvd (p := l) hm0
    rw [hv] at this
    exact this (by rw [hm', pow_two]; exact Nat.mul_dvd_mul_left l hd)
  rw [hm']
  have e1 : ((l * m' : ℕ) : ℂ_[l]) = (l : ℂ_[l]) * zc (m' : ℤ_[l]) := by simp [zc]
  rw [e1, norm_mul, T6_A_normL, tate_norm_zc₃, PadicInt.norm_natCast_eq_one_iff.mpr
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hnd), mul_one]

end PadicSections.G.SectionDatumSenTheory
