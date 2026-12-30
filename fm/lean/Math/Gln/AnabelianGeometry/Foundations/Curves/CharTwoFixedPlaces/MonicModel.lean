import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.WeightAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.AffineCentre
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.Transcendence
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.EvaluationKernel
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.AffineExistence

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanAffinePlaceExists

open Polynomial

def PP {k : Type} [Field k] (N : ℕ) (c : k) : k[X][X] :=
  X ^ 2 + (C (X ^ N) * X - C (X ^ (3 * N) + C (c ^ N) * X ^ N))

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem monicModel_lower_terms_degree_lt_two (N : ℕ) (c : k) :
    (C (X ^ N) * X - C (X ^ (3 * N) + C (c ^ N) * X ^ N) : k[X][X]).degree < 2 := by
  refine lt_of_le_of_lt ((degree_sub_le _ _).trans (max_le (degree_C_mul_X_le _)
    (degree_C_le.trans zero_le_one))) ?_
  norm_num

theorem monicModelPoly_monic (N : ℕ) (c : k) : (PP N c).Monic := monic_X_pow_add (monicModel_lower_terms_degree_lt_two N c)

theorem monicModelPoly_degree_eq_two (N : ℕ) (c : k) : (PP N c).degree = 2 := by
  unfold PP
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact monicModel_lower_terms_degree_lt_two N c), degree_X_pow]
  rfl

theorem bivariateAeval_monicModel_eq_zero (N : ℕ) (c : k) (z y : Y) (hz0 : z ≠ 0)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) :
    BivariateAeval z (z ^ N * y) (PP N c) = 0 := by
  have e : z ^ N * (algebraMap k Y c / z) ^ N = algebraMap k Y c ^ N := by
    rw [← mul_pow, mul_div_cancel₀ _ hz0]
  simp only [PP, map_add, map_sub, map_mul, map_pow, bivariateAeval_X, bivariateAeval_C,
    aeval_X, aeval_C, map_add, map_mul, map_pow]
  linear_combination z ^ (2 * N) * hrel + z ^ N * e

theorem bivariateEvalAtPoint_monicModel_eq_zero (N : ℕ) (c a b : k) (ha : a ≠ 0) (hab : b ^ 2 + b = a ^ N + (c / a) ^ N) :
    BivariateEvalAtPoint a (a ^ N * b) (PP N c) = 0 := by
  have e : a ^ N * (c / a) ^ N = c ^ N := by rw [← mul_pow, mul_div_cancel₀ _ ha]
  simp [BivariateEvalAtPoint, PP]
  linear_combination a ^ (2 * N) * hab + a ^ N * e

theorem ker (N : ℕ) (hN : Odd N) (c a b : k) (ha : a ≠ 0) (hab : b ^ 2 + b = a ^ N + (c / a) ^ N)
    (z y : Y) (hz : Transcendental k z) (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N)
    (Q : k[X][X]) (hQ : BivariateAeval z (z ^ N * y) Q = 0) :
    BivariateEvalAtPoint a (a ^ N * b) Q = 0 := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  have hm := monicModelPoly_monic N c
  have hsplit := modByMonic_add_div Q (PP N c)
  set R := Q %ₘ PP N c with hR
  have hevR : BivariateAeval z (z ^ N * y) R = 0 := by
    have := congrArg (BivariateAeval z (z ^ N * y)) hsplit
    rw [map_add, map_mul, bivariateAeval_monicModel_eq_zero N c z y hz0 hrel, zero_mul, add_zero, hQ] at this
    exact this
  have hdeg : R.degree ≤ 1 := by
    have := degree_modByMonic_lt Q hm
    rw [monicModelPoly_degree_eq_two] at this
    exact Order.le_of_lt_succ this
  have hRe := eq_X_add_C_of_degree_le_one hdeg
  obtain ⟨V, hV⟩ := exists_place_notMem_of_transcendental (k := k) z hz
  have h0 : aeval z (R.coeff 0) + aeval z (X ^ N * R.coeff 1) * y = 0 := by
    rw [hRe] at hevR
    simp only [map_add, map_mul, bivariateAeval_X, bivariateAeval_C] at hevR
    simp only [map_mul, map_pow, aeval_X]
    linear_combination hevR
  obtain ⟨h1, h2⟩ := KloostermanPoleValuation.indep N hN c z y hrel V hV _ _ h0
  have h3 : R.coeff 1 = 0 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ X_ne_zero)
  have hR0 : R = 0 := by rw [hRe, h1, h3]; simp
  rw [← hsplit, map_add, map_mul, bivariateEvalAtPoint_monicModel_eq_zero N c a b ha hab, zero_mul, add_zero, hR0, map_zero]

theorem exists_place_at_affine_point (N : ℕ) (hN : Odd N) (c a b : k) (ha : a ≠ 0)
    (hab : b ^ 2 + b = a ^ N + (c / a) ^ N)
    (z y : Y) (hz : Transcendental k z) (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) :
    ∃ V : B.HPlace k Y, V.1.valuation (z - algebraMap k Y a) < 1 ∧
      V.1.valuation (y - algebraMap k Y b) < 1 := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  set ev := BivariateAeval (k := k) z (z ^ N * y) with hev
  set A : Subring Y := ev.range
  have hu : z - algebraMap k Y a ∈ A := ⟨C X - C (C a), by
    simp [hev, bivariateAeval_C_X, bivariateAeval_CC]⟩
  have hw : z ^ N * y - algebraMap k Y (a ^ N * b) ∈ A := ⟨X - C (C (a ^ N * b)), by
    simp [hev, bivariateAeval_X, bivariateAeval_CC]⟩
  set I : Ideal A := Ideal.span {⟨_, hu⟩, ⟨_, hw⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp h1
    obtain ⟨α', hα'⟩ := α.2
    obtain ⟨β', hβ'⟩ := β.2
    have hval : ev (α' * (C X - C (C a)) + β' * (X - C (C (a ^ N * b))) - 1) = 0 := by
      have := congrArg Subtype.val hαβ
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      simp only [map_sub, map_add, map_mul, map_one, hev, bivariateAeval_C_X,
        bivariateAeval_X, bivariateAeval_CC]
      simp only [map_mul, map_pow] at this
      rw [← hev, hα', hβ']
      simp only [map_pow]
      linear_combination this
    have := ker N hN c a b ha hab z y hz hrel _ hval
    simp [BivariateEvalAtPoint] at this
  obtain ⟨V, hVA, hVI⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hun : z - algebraMap k Y a ∈ V.nonunits := hVI ⟨⟨_, hu⟩, Ideal.subset_span (by simp), rfl⟩
  have hwn : z ^ N * y - algebraMap k Y (a ^ N * b) ∈ V.nonunits :=
    hVI ⟨⟨_, hw⟩, Ideal.subset_span (by simp), rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hun hwn
  have hu0 : z - algebraMap k Y a ≠ 0 := by
    intro h
    apply hz
    exact ⟨X - C a, X_sub_C_ne_zero a, by simp [sub_eq_zero.mp h]⟩
  let W : B.HPlace k Y :=
    ⟨V, fun c => hVA ⟨C (C c), bivariateAeval_CC z _ c⟩, valuationSubring_ne_top_of_valuation_lt_one V _ hu0 hun⟩
  refine ⟨W, hun, ?_⟩
  have hzi : z⁻¹ ∈ W.1 := KloostermanFixedPlaceAux.inv_mem W ha hun
  have haY : algebraMap k Y a ≠ 0 := by simpa using ha
  have e : y - algebraMap k Y b = (z ^ N * y - algebraMap k Y (a ^ N * b)) * z⁻¹ ^ N +
      algebraMap k Y (a ^ N * b) * (z⁻¹ ^ N - algebraMap k Y a⁻¹ ^ N) := by
    have h1 : z ^ N * z⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    have h2 : algebraMap k Y a ^ N * (algebraMap k Y a)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ haY, one_pow]
    simp only [map_mul, map_pow, map_inv₀]
    linear_combination (-y) * h1 + (algebraMap k Y b) * h2
  change W.1.valuation (y - algebraMap k Y b) < 1
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact mul_lt_one_of_lt_of_le hwn ((W.1.valuation_le_one_iff _).2 (W.1.pow_mem hzi _))
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 _)))
      (KloostermanPlaceResidue.valuation_pow_sub_pow_lt_one₁₄ W.1 hzi (W.2.1 _) (KloostermanPlaceResidue.valuation_inv_sub_inv_lt_one W ha hz0 hzi hun) N)

end

end KloostermanAffinePlaceExists
end G
end PadicSections
