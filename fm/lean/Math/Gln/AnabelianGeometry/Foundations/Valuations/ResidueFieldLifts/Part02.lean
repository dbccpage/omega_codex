import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.PolynomialNormalization
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n)

theorem valuation_algebraMap_integer_le_one (c : b.O) : (M.V i).valuation (algebraMap Ω F c) ≤ 1 :=
  ((M.V i).valuation_le_one_iff _).2 ((algebraMap_mem_valuationRing_iff M i).2 c.2)

theorem reduction_mul_aeval_eq_aeval {a : F} (ha : a ∈ M.V i) {P Q : Polynomial b.O}
    (h : a * (PolynomialEvalValuationRing M i Q : F) = PolynomialEvalValuationRing M i P) :
    M.red i a * aeval (M.red i M.t) (Q.map b.r) = aeval (M.red i M.t) (P.map b.r) := by
  have : (⟨a, ha⟩ : M.V i) * PolynomialEvalValuationRing M i Q = PolynomialEvalValuationRing M i P := Subtype.ext h
  have h2 := congrArg (M.R i) this
  rw [map_mul, residueMap_polynomialEvalValuationRing, residueMap_polynomialEvalValuationRing] at h2
  rw [reduction_eq_residueMap M i ha]; exact h2

theorem exists_mul_polynomialEval_eq_of_mem_adjoin {a : F} (ha : a ∈ Ω⟮M.t⟯) (hv : a ∈ M.V i) :
    ∃ P Q : Polynomial b.O, Q.map b.r ≠ 0 ∧ a * (PolynomialEvalValuationRing M i Q : F) = PolynomialEvalValuationRing M i P := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff Ω _).1 ha
  by_cases hp : p = 0
  · exact ⟨0, 1, by simp, by simp [hp]⟩
  by_cases hq : q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  obtain ⟨c, hc, p', hp'1, rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b p hp
  obtain ⟨d, hd, q', hq'1, rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b q hq
  simp only [map_mul, aeval_C] at hv ⊢
  rw [← polynomialEvalValuationRing_coe M i, ← polynomialEvalValuationRing_coe M i] at hv ⊢
  have hq0 := polynomialEvalValuationRing_ne M i hq'1
  have hd0 : algebraMap Ω F d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have key : algebraMap Ω F c * (PolynomialEvalValuationRing M i p' : F) / (algebraMap Ω F d * PolynomialEvalValuationRing M i q') =
      algebraMap Ω F (c / d) * ((PolynomialEvalValuationRing M i p' : F) / PolynomialEvalValuationRing M i q') := by
    rw [map_div₀]; field_simp
  rw [key] at hv ⊢
  have he : c / d ∈ b.O := by
    rw [← algebraMap_mem_valuationRing_iff M i, ← ValuationSubring.valuation_le_one_iff]
    have hv' : (M.V i).valuation (algebraMap Ω F (c / d)) * ((M.V i).valuation
        (PolynomialEvalValuationRing M i p' : F) / (M.V i).valuation (PolynomialEvalValuationRing M i q' : F)) ≤ 1 := by
      rw [← map_div₀, ← map_mul, ValuationSubring.valuation_le_one_iff]; exact hv
    rwa [polynomialEvalValuationRing_unit M i hp'1, polynomialEvalValuationRing_unit M i hq'1, div_one, mul_one] at hv'
  refine ⟨C ⟨c / d, he⟩ * p', q', hq'1, ?_⟩
  have hC : (PolynomialEvalValuationRing M i (C ⟨c / d, he⟩) : F) = algebraMap Ω F (c / d) := by
    unfold PolynomialEvalValuationRing; rw [coe_eval₂RingHom, eval₂_C]; rfl
  rw [map_mul, MulMemClass.coe_mul, hC]
  field_simp

theorem reduction_mem_adjoin_reduction {a : F} (ha : a ∈ Ω⟮M.t⟯) (hv : a ∈ M.V i) :
    M.red i a ∈ κ⟮M.red i M.t⟯ := by
  obtain ⟨P, Q, hQ, he⟩ := exists_mul_polynomialEval_eq_of_mem_adjoin M i ha hv
  have h2 := reduction_mul_aeval_eq_aeval M i hv he
  have hQ0 : aeval (M.red i M.t) (Q.map b.r) ≠ 0 := fun h => transcendental_reduction_coordinate₂ M i ⟨_, hQ, h⟩
  rw [eq_div_of_mul_eq hQ0 h2]
  exact (mem_adjoin_simple_iff κ _).2 ⟨P.map b.r, Q.map b.r, rfl⟩

omit M i in
theorem prime_natCast_ne_zero_functionField (b : ConstantFieldWithResidueMap l Ω κ) : ((l : ℕ) : F) ≠ 0 := by
  have h : ((l : ℕ) : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have h2 : ((l : ℕ) : Ω) ≠ 0 := by
    intro h0; apply h; rw [← map_natCast b.j, h0, map_zero]
  rw [← map_natCast (algebraMap Ω F)]
  exact (_root_.map_ne_zero _).2 h2

theorem valuation_prime_lt_one₂ (hc : CharP κ l) : (M.V i).valuation ((l : ℕ) : F) < 1 := by
  have h := (residueMap_eq_zero_iff₃ M i (ConstToValuationRing M i (l : b.O))).1 (by
    rw [residueMap_const, map_natCast, CharP.cast_eq_zero, map_zero])
  simpa [constToValuationRing_coe] using h

theorem valuation_le_of_mem_span_prime {c : b.O} (h : c ∈ Ideal.span {(l : b.O)}) :
    (M.V i).valuation (algebraMap Ω F c) ≤ (M.V i).valuation ((l : ℕ) : F) := by
  obtain ⟨o, rfl⟩ := Ideal.mem_span_singleton'.1 h
  have : algebraMap Ω F ((o * (l : b.O) : b.O) : Ω) = algebraMap Ω F o * ((l : ℕ) : F) := by
    simp
  rw [this, map_mul]
  exact mul_le_of_le_one_left' (valuation_algebraMap_integer_le_one M i o)

end
end PadicSections.G.LocalCurveModels
