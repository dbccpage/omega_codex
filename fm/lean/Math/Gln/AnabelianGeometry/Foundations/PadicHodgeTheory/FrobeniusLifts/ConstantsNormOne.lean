import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.PushedPlaceStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y1cVa
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem val_valuation_le_one {V : HPlace K L} {f : L} {c : K} (h : Val V f c) : V.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap K L c) + algebraMap K L c := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le (le_of_lt h) ?_)
  exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem val_add_at_place {V : HPlace K L} {f g : L} {c d : K} (hf : Val V f c) (hg : Val V g d) : Val V (f + g) (c + d) := by
  show V.1.valuation (f + g - algebraMap K L (c + d)) < 1
  have e : f + g - algebraMap K L (c + d) = (f - algebraMap K L c) + (g - algebraMap K L d) := by rw [map_add]; ring
  rw [e]; exact Valuation.map_add_lt _ hf hg

theorem val_mul_at_place₂ {V : HPlace K L} {f g : L} {c d : K} (hf : Val V f c) (hg : Val V g d) : Val V (f * g) (c * d) := by
  show V.1.valuation (f * g - algebraMap K L (c * d)) < 1
  have e : f * g - algebraMap K L (c * d) = f * (g - algebraMap K L d) + algebraMap K L d * (f - algebraMap K L c) := by
    rw [map_mul]; ring
  rw [e]
  have hd : V.1.valuation (algebraMap K L d) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 d)
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_valuation_le_one hf)) hg
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hd) hf

theorem val_algebraMap₂ (V : HPlace K L) (c : K) : Val V (algebraMap K L c) c := by
  show V.1.valuation (algebraMap K L c - algebraMap K L c) < 1
  rw [sub_self, map_zero]; exact zero_lt_one

theorem eq_of_val_of_val {V : HPlace K L} {f : L} {c d : K} (hc : Val V f c) (hd : Val V f d) : c = d :=
  PadicSections.V.valueAtPlace_unique hc hd
end Y1cVa

theorem valuation_comap_lt_one {K L : Type} [Field K] [Field L] (R : ValuationSubring L) (φ : K →+* L) (x : K)
    (h : R.valuation (φ x) < 1) : (R.comap φ).valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : x ∈ R.comap φ := by
    rw [ValuationSubring.mem_comap]; exact (R.valuation_le_one_iff _).1 h.le
  have h2 := ((R.comap φ).valuation_le_one_iff _).2 h1
  rcases lt_or_eq_of_le h2 with h3 | h3
  · exact h3
  · exfalso
    have h4 : x⁻¹ ∈ R.comap φ := (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, h3, inv_one])
    rw [ValuationSubring.mem_comap, map_inv₀] at h4
    have h5 := (R.valuation_le_one_iff _).2 h4
    rw [map_inv₀] at h5
    have h6 : R.valuation (φ x) ≠ 0 := by simpa using hx
    exact absurd h (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h6)).1 h5))

theorem norm_le_one_of_isIntegral_int₂ {T : Type} [NormedField T] [IsUltrametricDist T] (y : T) (h : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  by_contra hy
  push Not at hy
  obtain ⟨p, hm, hp⟩ := h
  have h1 := hp
  rw [hm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h1
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h1
  have h2 : y ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, algebraMap ℤ T (p.coeff i) * y ^ i :=
    eq_neg_of_add_eq_zero_left h1
  rcases Nat.eq_zero_or_pos p.natDegree with hn | hn
  · rw [hn] at h2; simp at h2
  have hb : ‖∑ i ∈ Finset.range p.natDegree, algebraMap ℤ T (p.coeff i) * y ^ i‖ ≤ ‖y‖ ^ (p.natDegree - 1) :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [norm_mul, norm_pow, eq_intCast]
      have hi' : i ≤ p.natDegree - 1 := by have := Finset.mem_range.1 hi; omega
      exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one T _)).trans
        (pow_le_pow_right₀ hy.le hi')
  have h3 : ‖y‖ ^ p.natDegree ≤ ‖y‖ ^ (p.natDegree - 1) := by rw [← norm_pow, h2, norm_neg]; exact hb
  have h4 : ‖y‖ ^ (p.natDegree - 1) < ‖y‖ ^ p.natDegree := pow_lt_pow_right₀ hy (by omega)
  linarith

theorem norm_algebraMap_eq_one_of_isIntegral {κ T : Type} [Field κ] [NormedField T] [IsUltrametricDist T] [Algebra κ T]
    (hI : ∀ c : κ, IsIntegral ℤ c) (c : κ) (hc : c ≠ 0) : ‖algebraMap κ T c‖ = 1 := by
  have h1 := norm_le_one_of_isIntegral_int₂ _ ((hI c).map (algebraMap κ T).toIntAlgHom)
  have h2 := norm_le_one_of_isIntegral_int₂ _ ((hI c⁻¹).map (algebraMap κ T).toIntAlgHom)
  have e : ‖algebraMap κ T c‖ * ‖algebraMap κ T c⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, norm_one]
  simp only [RingHom.toIntAlgHom_apply] at h1 h2
  nlinarith [norm_nonneg (algebraMap κ T c), norm_nonneg (algebraMap κ T c⁻¹)]
end PadicSections.G.LocalCurveModels
