import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.Truncation

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hc : C.HasLaurentCoefficients)
  {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t)
include hc ht

def TaylorPolynomialAtPlace (M : ℕ) (f : C.F) : Polynomial Ω :=
  ∑ n ∈ Finset.range (M + 1), Polynomial.C (C.cf V t (-(n : ℤ)) f) * Polynomial.X ^ n

omit hc ht in
theorem coeff_taylorPolynomialAtPlace (M : ℕ) (f : C.F) (d : ℕ) :
    (TaylorPolynomialAtPlace (V := V) (t := t) M f).coeff d = if d ≤ M then C.cf V t (-(d : ℤ)) f else 0 := by
  unfold TaylorPolynomialAtPlace
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hd
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · exact Finset.sum_eq_zero fun n hn => by
      rw [if_neg (fun h => hd (by rw [h]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))), mul_zero]

theorem laurentCoeff_mul_eq_sum_antidiagonal (M : ℕ) (f g : C.F) (hf : f ∈ V.1) (hg : g ∈ V.1) (n : ℕ) (hn : n ≤ M) :
    C.cf V t (-(n : ℤ)) (f * g) =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)), C.cf V t (-(x.1 : ℤ)) f * C.cf V t (-(x.2 : ℤ)) g := by
  set F := TaylorTruncation (V := V) (t := t) M f
  set G := TaylorTruncation (V := V) (t := t) M g
  have h1 := valuation_sub_taylorTruncation hc ht M f hf
  have h2 := valuation_sub_taylorTruncation hc ht M g hg
  have hvg : V.1.valuation g ≤ 1 := (V.1.valuation_le_one_iff _).2 hg
  have hvF : V.1.valuation F ≤ 1 := by
    have e : F = f - (f - F) := by ring
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le ((V.1.valuation_le_one_iff _).2 hf) ?_)
    refine h1.trans ?_
    rw [neg_neg, ← zpow_zero (V.1.valuation t)]
    exact (valuation_unif_zpow_le_iff₄ ht _ _).2 (by omega)
  have hdiff : V.1.valuation (f * g - F * G) ≤ V.1.valuation t ^ (-(-((M : ℤ) + 1))) := by
    have e : f * g - F * G = (f - F) * g + F * (g - G) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc V.1.valuation (f - F) * V.1.valuation g ≤ V.1.valuation t ^ (-(-((M : ℤ) + 1))) * 1 :=
            mul_le_mul' h1 hvg
        _ = _ := mul_one _
    · rw [map_mul]
      calc V.1.valuation F * V.1.valuation (g - G) ≤ 1 * V.1.valuation t ^ (-(-((M : ℤ) + 1))) :=
            mul_le_mul' hvF h2
        _ = _ := one_mul _
  have hz := ((hc V t ht).2.2.1 _ _).mp hdiff (-(n : ℤ)) (by omega)
  have hsub := (LaurentCoeffAsLinearMap hc ht (-(n : ℤ))).map_sub (f * g) (F * G)
  simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at hsub
  rw [hz] at hsub
  have hfg : C.cf V t (-(n : ℤ)) (f * g) = C.cf V t (-(n : ℤ)) (F * G) := by
    linear_combination -hsub
  rw [hfg]
  have hFG : F * G = ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      algebraMap Ω C.F (C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g) * t ^ (a + b) := by
    simp only [F, G, TaylorTruncation]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [map_mul, pow_add]; ring
  have hlin : ∀ (a b : ℕ), C.cf V t (-(n : ℤ))
      (algebraMap Ω C.F (C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g) * t ^ (a + b)) =
      C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g * (if a + b = n then 1 else 0) := by
    intro a b
    rw [← Algebra.smul_def]
    have h1 := (LaurentCoeffAsLinearMap hc ht (-(n : ℤ))).map_smul (C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g) (t ^ (a + b))
    simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h1
    rw [h1, laurentCoeff_uniformizer_pow hc ht]
    congr 1
    by_cases hab : a + b = n
    · rw [if_pos hab, if_pos (by rw [← hab])]
    · rw [if_neg hab, if_neg (by intro h; apply hab; omega)]
  rw [hFG]
  have hs1 := map_sum (LaurentCoeffAsLinearMap hc ht (-(n : ℤ))) (fun a : ℕ => ∑ b ∈ Finset.range (M + 1),
      algebraMap Ω C.F (C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g) * t ^ (a + b)) (Finset.range (M + 1))
  simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at hs1
  rw [hs1]
  have hs2 : ∀ a : ℕ, C.cf V t (-(n : ℤ)) (∑ b ∈ Finset.range (M + 1),
      algebraMap Ω C.F (C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g) * t ^ (a + b)) =
      ∑ b ∈ Finset.range (M + 1), C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g *
        (if a + b = n then 1 else 0) := by
    intro a
    have := map_sum (LaurentCoeffAsLinearMap hc ht (-(n : ℤ))) (fun b : ℕ =>
      algebraMap Ω C.F (C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g) * t ^ (a + b)) (Finset.range (M + 1))
    simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
    exact Finset.sum_congr rfl fun b _ => hlin a b
  simp_rw [hs2]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs3 : ∀ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      C.cf V t (-(a : ℤ)) f * C.cf V t (-(b : ℤ)) g * (if a + b = n then 1 else 0) =
      if a ≤ n then C.cf V t (-(a : ℤ)) f * C.cf V t (-((n - a : ℕ) : ℤ)) g else 0 := by
    intro a _
    split_ifs with han
    · rw [Finset.sum_eq_single (n - a)]
      · rw [if_pos (by omega), mul_one]
      · intro b _ hb; rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · exact Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl hs3, ← Finset.sum_filter]
  have hfil : (Finset.range (M + 1)).filter (fun a => a ≤ n) = Finset.range (n + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil]

end

end PadicSections.G
