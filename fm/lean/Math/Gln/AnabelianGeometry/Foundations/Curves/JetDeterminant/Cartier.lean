import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem dd_const_mul₂ (c : k) (g : F) :
    dd (k := k) (algebraMap k F c * g) = algebraMap k F c • dd (k := k) g := by
  simp only [dd]
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]

theorem pow_smul_differential_of_succ_lt_char {p : ℕ} [CharP k p] (t : F) (e : ℕ) (he : e + 1 < p) :
    t ^ e • dd (k := k) t = dd (k := k) (algebraMap k F (((e + 1 : ℕ) : k)⁻¹) * t ^ (e + 1)) := by
  have hc : ((e + 1 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos e) h
    omega
  rw [dd_const_mul₂]
  simp only [dd]
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]
  rw [← map_natCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

theorem cartier_pow_smul_dd {p : ℕ} [CharP k p] (hp : p.Prime)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C) (t : F) (e : ℕ)
    (he : e ≤ 2 * p - 2) : C (t ^ e • dd (k := k) t) = if e = p - 1 then dd (k := k) t else 0 := by
  have hp2 := hp.two_le
  rcases lt_trichotomy (e + 1) p with h | h | h
  · rw [if_neg (by omega), pow_smul_differential_of_succ_lt_char (p := p) t e h, hC.exact]
  · have he' : e = p - 1 := by omega
    subst he'
    rw [if_pos rfl, hC.log]
  · rw [if_neg (by omega)]
    have h1 : t ^ e • dd (k := k) t = t ^ p • (t ^ (e - p) • dd (k := k) t) := by
      rw [smul_smul, ← pow_add]
      congr 2
      omega
    rw [h1, hC.semi, pow_smul_differential_of_succ_lt_char (p := p) t (e - p) (by omega), hC.exact, smul_zero]

theorem cartier_pow_smul_pthPower_expansion {p : ℕ} [CharP k p] (hp : p.Prime)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C) (t : F)
    (a : Fin p → F) (s : Fin p) :
    C (t ^ (p - 1 - (s : ℕ)) • ((∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t)) =
      a s • dd (k := k) t := by
  rw [smul_smul, Finset.mul_sum, Finset.sum_smul, map_sum]
  have key : ∀ j : Fin p, C ((t ^ (p - 1 - (s : ℕ)) * (a j ^ p * t ^ (j : ℕ))) • dd (k := k) t) =
      if j = s then a s • dd (k := k) t else 0 := by
    intro j
    have hs := s.isLt
    have hj := j.isLt
    have h1 : (t ^ (p - 1 - (s : ℕ)) * (a j ^ p * t ^ (j : ℕ))) • dd (k := k) t =
        a j ^ p • (t ^ (p - 1 - (s : ℕ) + j) • dd (k := k) t) := by
      rw [smul_smul, pow_add]
      congr 1
      ring
    rw [h1, hC.semi, cartier_pow_smul_dd hp hC t _ (by omega)]
    by_cases hjs : j = s
    · subst hjs
      rw [if_pos (by omega), if_pos rfl]
    · rw [if_neg (by intro h; apply hjs; ext; omega), if_neg hjs, smul_zero]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_ite_eq']
  simp

theorem differential_pow_char {p : ℕ} [CharP k p] (a : F) : dd (k := k) (a ^ p) = 0 := by
  simp only [dd]
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]

theorem exists_differential_eq_of_top_coeff_eq_zero {p : ℕ} [CharP k p] (hp : p.Prime) (t : F) (a : Fin p → F)
    (ha : ∀ j : Fin p, (j : ℕ) = p - 1 → a j = 0) :
    ∃ g : F, dd (k := k) g = (∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t := by
  refine ⟨∑ j : Fin p, a j ^ p * (algebraMap k F (((j + 1 : ℕ) : k)⁻¹) * t ^ ((j : ℕ) + 1)), ?_⟩
  simp only [dd] at *
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := j.isLt
  rw [Derivation.leibniz]
  have h0 : (KaehlerDifferential.D k F) (a j ^ p) = 0 := differential_pow_char (k := k) (a j)
  rw [h0, smul_zero, add_zero]
  by_cases hjp : (j : ℕ) + 1 < p
  · have hl := pow_smul_differential_of_succ_lt_char (k := k) (p := p) t j hjp
    simp only [dd] at hl
    rw [← hl, smul_smul]
  · rw [ha j (by omega)]
    simp [zero_pow hp.ne_zero]

end G
end PadicSections
