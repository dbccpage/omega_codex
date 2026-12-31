import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.TaylorPolynomial

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hc : C.HasLaurentCoefficients)
  {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t)
include hc ht

def OnePointTruncatedTaylorHom (M : ℕ) : V.1.toSubring →+* Polynomial Ω ⧸ Ideal.span {(Polynomial.X : Polynomial Ω) ^ (M + 1)} where
  toFun f := Ideal.Quotient.mk _ (TaylorPolynomialAtPlace (V := V) (t := t) M f)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial Ω) ^ (M + 1)}))]
    congr 1
    ext d
    rw [coeff_taylorPolynomialAtPlace, Polynomial.coeff_one]
    have h1 : ((1 : V.1.toSubring) : C.F) = t ^ 0 := by simp
    rw [h1, laurentCoeff_uniformizer_pow hc ht]
    split_ifs <;> first | rfl | omega | simp_all
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext d
    rw [Polynomial.coeff_add, coeff_taylorPolynomialAtPlace, coeff_taylorPolynomialAtPlace, coeff_taylorPolynomialAtPlace]
    split_ifs
    · have := (LaurentCoeffAsLinearMap hc ht (-(d : ℤ))).map_add f g
      simpa [LaurentCoeffAsLinearMap] using this
    · simp
  map_mul' f g := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_taylorPolynomialAtPlace, if_pos (by omega)]
    push_cast
    rw [laurentCoeff_mul_eq_sum_antidiagonal hc ht M f g f.2 g.2 d (by omega), sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_taylorPolynomialAtPlace, coeff_taylorPolynomialAtPlace, if_pos (by omega), if_pos (by omega)]
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial Ω) ^ (M + 1)}))]
    congr 1
    ext d
    rw [coeff_taylorPolynomialAtPlace, Polynomial.coeff_zero]
    split_ifs
    · exact Cv.laurentCoeff_zero hc ht _
    · rfl

end

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hc : C.HasLaurentCoefficients)
  {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t)

def TruncatedTaylorHomInVariable (M g : ℕ) (i0 : Fin g) : V.1.toSubring →+* MvPolynomial (Fin g) Ω ⧸
    Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) Ω) ^ (M + 1)) :=
  (Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial Ω) ^ (M + 1)})
    ((Ideal.Quotient.mk _).comp (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin g) Ω)).toRingHom)
    (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Polynomial.aeval_X, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i0, rfl⟩))).comp (OnePointTruncatedTaylorHom hc ht M)

theorem truncatedTaylorHomInVariable_unif (M g : ℕ) (i0 : Fin g) (htm : t ∈ V.1) :
    TruncatedTaylorHomInVariable hc ht M g i0 ⟨t, htm⟩ = Ideal.Quotient.mk _ (MvPolynomial.X i0) := by
  simp only [TruncatedTaylorHomInVariable, OnePointTruncatedTaylorHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [Ideal.Quotient.eq]
  have hT : TaylorPolynomialAtPlace (V := V) (t := t) M t = if 1 ≤ M then Polynomial.X else 0 := by
    ext d
    rw [coeff_taylorPolynomialAtPlace]
    have h1 : C.cf V t (-(d : ℤ)) t = C.cf V t (-(d : ℤ)) (t ^ 1) := by rw [pow_one]
    rw [h1, laurentCoeff_uniformizer_pow hc ht]
    split_ifs with h2 h3 h3 <;> simp [Polynomial.coeff_X] <;> omega
  rw [hT]
  split_ifs with hM
  · rw [Polynomial.aeval_X, sub_self]; exact zero_mem _
  · rw [map_zero, zero_sub, neg_mem_iff]
    have : M = 0 := by omega
    subst this
    exact Ideal.subset_span ⟨i0, by simp⟩

theorem truncatedTaylorHomInVariable_const (M g : ℕ) (i0 : Fin g) (f : V.1.toSubring) :
    ∃ q : MvPolynomial (Fin g) Ω, TruncatedTaylorHomInVariable hc ht M g i0 f = Ideal.Quotient.mk _ q ∧
      MvPolynomial.constantCoeff q = C.cf V t 0 f := by
  refine ⟨Polynomial.aeval (MvPolynomial.X i0) (TaylorPolynomialAtPlace (V := V) (t := t) M f), ?_, ?_⟩
  · simp only [TruncatedTaylorHomInVariable, OnePointTruncatedTaylorHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · have : MvPolynomial.constantCoeff (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin g) Ω)
        (TaylorPolynomialAtPlace (V := V) (t := t) M f)) = (TaylorPolynomialAtPlace (V := V) (t := t) M f).coeff 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
      simp only [map_mul, map_pow, MvPolynomial.constantCoeff_X]
      rw [Finset.sum_eq_single 0]
      · simp [MvPolynomial.algebraMap_eq]
      · intro b _ hb; rw [zero_pow hb, mul_zero]
      · intro h; simp at h
    rw [this, coeff_taylorPolynomialAtPlace, if_pos (Nat.zero_le _)]
    simp

end

end PadicSections.G
