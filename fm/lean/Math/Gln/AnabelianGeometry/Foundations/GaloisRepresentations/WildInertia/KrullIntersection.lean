import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] PadicIntAlgebra

theorem isPadicIntIntegral_iff_isIntegral (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] (x : E) :
    IsPadicIntIntegral l x ↔ IsIntegral ℤ_[l] x := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    rw [Polynomial.eval_map] at h
    exact h
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    rw [Polynomial.eval_map]
    exact h

theorem padic_norm_le_one_of_isIntegral (l : ℕ) [Fact l.Prime] (q : ℚ_[l]) (h : IsIntegral ℤ_[l] q) :
    ‖q‖ ≤ 1 := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[l]) (K := ℚ_[l])).1 h
  exact y.2

theorem exists_not_isPadicIntIntegral_div_pow (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] (x : E) (hx : x ≠ 0) : ∃ k : ℕ, ¬ IsPadicIntIntegral l (x / (l : E) ^ k) := by
  have := isScalarTower_padicInt_padic l E
  set n := Algebra.norm ℚ_[l] x with hn
  have hn0 : n ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖n‖)⁻¹ hl1
  refine ⟨k, fun h => ?_⟩
  rw [isPadicIntIntegral_iff_isIntegral] at h
  have hi := Algebra.isIntegral_norm ℚ_[l] h
  have hle := padic_norm_le_one_of_isIntegral l _ hi
  set d := Module.finrank ℚ_[l] E
  have hd : 1 ≤ d := Module.finrank_pos
  have e : x / (l : E) ^ k = x * algebraMap ℚ_[l] E (((l : ℚ_[l]) ^ k)⁻¹) := by
    rw [map_inv₀, map_pow, map_natCast, div_eq_mul_inv]
  rw [e, map_mul, Algebra.norm_algebraMap, norm_mul, norm_pow, norm_inv, norm_pow,
    Padic.norm_p, ← hn] at hle
  simp only [inv_pow, inv_inv] at hle
  have h1 : (l : ℝ) ^ k ≤ ((l : ℝ) ^ k) ^ d := by
    calc (l : ℝ) ^ k = ((l : ℝ) ^ k) ^ 1 := (pow_one _).symm
      _ ≤ ((l : ℝ) ^ k) ^ d := pow_le_pow_right₀ (one_le_pow₀ hl1.le) hd
  have h2 : 1 < ‖n‖ * (l : ℝ) ^ k := by
    have := mul_lt_mul_of_pos_left hk hnpos
    rwa [mul_inv_cancel₀ hnpos.ne'] at this
  have h3 : ‖n‖ * (l : ℝ) ^ k ≤ ‖n‖ * ((l : ℝ) ^ k) ^ d := mul_le_mul_of_nonneg_left h1 hnpos.le
  linarith

end G
end PadicSections
