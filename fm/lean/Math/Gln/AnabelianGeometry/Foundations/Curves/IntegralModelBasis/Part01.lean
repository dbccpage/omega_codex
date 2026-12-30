import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.BasisStatement
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.FundamentalInequality
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace LtL_M1b_P34
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_sum {N : ℕ} (e : Fin N → F) (he : ∀ s i, e s ∈ M.V i) (p : Fin N → Polynomial b.O) (i : Fin M.n) :
    (∑ s, aeval M.t ((p s).map b.O.subtype) * e s) ∈ M.V i ∧
    M.red i (∑ s, aeval M.t ((p s).map b.O.subtype) * e s) =
      ∑ s, aeval (M.red i M.t) ((p s).map b.r) * M.red i (e s) := by
  set y : M.V i := ∑ s, PolynomialEvalValuationRing M i (p s) * ⟨e s, he s i⟩ with hydef
  have hy : (y : F) = ∑ s, aeval M.t ((p s).map b.O.subtype) * e s := by
    rw [hydef]; push_cast; simp only [polynomialEvalValuationRing_coe]
  refine ⟨hy ▸ y.2, ?_⟩
  rw [← hy, reduction_eq_residueMap M i y.2, Subtype.coe_eta, hydef, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, residueMap_polynomialEvalValuationRing, reduction_eq_residueMap M i (he s i)]

theorem Z {N : ℕ} (e : Fin N → F) (he : ∀ s i, e s ∈ M.V i) (hIn : ResiduesIndependent M e)
    (p : Fin N → Polynomial b.O) (s0 : Fin N) (hs0 : (p s0).map b.r ≠ 0) :
    ∃ i, M.red i (∑ s, aeval M.t ((p s).map b.O.subtype) * e s) ≠ 0 := by
  by_contra h
  push Not at h
  have := hIn (fun s => (p s).map b.r) (fun i => by rw [← (red_sum M e he p i).2]; exact h i)
  exact hs0 (congrFun this s0)

theorem ex_i {N : ℕ} (e : Fin N → F) (hIn : ResiduesIndependent M e) (s : Fin N) : Nonempty (Fin M.n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hIn (fun _ => 1) (fun i => h.elim i)
  exact one_ne_zero (congrFun this s)

theorem nrm (i : Fin M.n) {N : ℕ} (g : Fin N → F) (hg : ∀ s, g s ∈ Ω⟮M.t⟯) (s1 : Fin N) (hs1 : g s1 ≠ 0) :
    ∃ (C0 : Ω) (p : Fin N → Polynomial b.O) (D : Polynomial b.O) (s0 : Fin N), C0 ≠ 0 ∧ D.map b.r ≠ 0 ∧
      (p s0).map b.r ≠ 0 ∧
      ∀ s, aeval M.t (D.map b.O.subtype) * g s = algebraMap Ω F C0 * aeval M.t ((p s).map b.O.subtype) := by
  have hrep : ∀ s, ∃ c : Ω, ∃ P Q : Polynomial b.O, Q.map b.r ≠ 0 ∧ (g s ≠ 0 → c ≠ 0 ∧ P.map b.r ≠ 0) ∧
      (g s = 0 → c = 0) ∧
      g s * aeval M.t (Q.map b.O.subtype) = algebraMap Ω F c * aeval M.t (P.map b.O.subtype) := by
    intro s
    by_cases h : g s = 0
    · exact ⟨0, 0, 1, by simp, fun h' => absurd h h', fun _ => rfl, by simp [h]⟩
    · obtain ⟨c, hc, P, Q, hP, hQ, hrel⟩ := exists_primitive_fraction_form M i (hg s) h
      exact ⟨c, P, Q, hQ, fun _ => ⟨hc, hP⟩, fun h' => absurd h' h, hrel⟩
  choose c P Q hQ hcP hc0 hrel using hrep
  obtain ⟨s0, -, hmax⟩ := Finset.univ.exists_max_image (fun s => ‖b.j (c s)‖) ⟨s1, Finset.mem_univ _⟩
  have hC1 : c s1 ≠ 0 := ((hcP s1) hs1).1
  have hC0 : c s0 ≠ 0 := by
    intro h
    have h1 := hmax s1 (Finset.mem_univ _)
    rw [h, map_zero, norm_zero] at h1
    exact (norm_ne_zero_iff.2 ((_root_.map_ne_zero b.j).2 hC1)) (le_antisymm h1 (norm_nonneg _))
  have hg0 : g s0 ≠ 0 := fun h => hC0 (hc0 s0 h)
  have hP0 := ((hcP s0) hg0).2
  have hq : ∀ s, c s / c s0 ∈ b.O := fun s => by
    rw [b.ok.2.2.1, map_div₀, norm_div]
    exact div_le_one_of_le₀ (hmax s (Finset.mem_univ _)) (norm_nonneg _)
  refine ⟨c s0, fun s => C ⟨c s / c s0, hq s⟩ * P s * ∏ s' ∈ Finset.univ.erase s, Q s', ∏ s', Q s', s0,
    hC0, ?_, ?_, ?_⟩
  · rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => hQ s
  · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    have h1 : b.r ⟨c s0 / c s0, hq s0⟩ = 1 := by
      have : (⟨c s0 / c s0, hq s0⟩ : b.O) = 1 := Subtype.ext (div_self hC0)
      rw [this, map_one]
    rw [h1, map_one, one_mul]
    exact mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun s _ => hQ s)
  · intro s
    have hC0F : algebraMap Ω F (c s0) ≠ 0 := (_root_.map_ne_zero _).2 hC0
    rw [Polynomial.map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, map_mul, map_prod, aeval_C]
    have hd : algebraMap Ω F (b.O.subtype ⟨c s / c s0, hq s⟩) = algebraMap Ω F (c s) / algebraMap Ω F (c s0) :=
      map_div₀ _ _ _
    rw [hd]
    field_simp
    linear_combination (∏ x ∈ Finset.univ.erase s, aeval M.t ((Q x).map b.O.subtype)) * hrel s

theorem red_map_zero (j : Fin M.n) : M.red j 0 = 0 := by
  rw [reduction_eq_residueMap M j (zero_mem _)]
  exact map_zero (M.R j)

end
end LtL_M1b_P34

open LtL_M1b_P34 in
theorem residueLiftsIndependent_holds : ResidueLiftsIndependent := by
  intro l _ Ω κ F _ _ _ _ b M N e he hIn
  rw [Fintype.linearIndependent_iff]
  intro g hg s1
  by_contra hs1
  obtain ⟨i⟩ := ex_i M e hIn s1
  have hs1' : (g s1 : F) ≠ 0 := fun h => hs1 (Subtype.ext h)
  obtain ⟨C0, p, D, s0, hC0, hD, hp0, hrel⟩ := nrm M i (fun s => (g s : F)) (fun s => (g s).2) s1 hs1'
  obtain ⟨j, hj⟩ := Z M e he hIn p s0 hp0
  apply hj
  have h1 : ∑ s, (g s : F) * e s = 0 := by rw [← hg]; simp [IntermediateField.smul_def]
  have h2 : algebraMap Ω F C0 * ∑ s, aeval M.t ((p s).map b.O.subtype) * e s =
      aeval M.t (D.map b.O.subtype) * ∑ s, (g s : F) * e s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, hrel s]
  rw [h1, mul_zero] at h2
  rw [(mul_eq_zero.1 h2).resolve_left ((_root_.map_ne_zero _).2 hC0)]
  exact red_map_zero M j

open LtL_M1b_P34 in
theorem integralCoeffsUpToUnitDenominator_holds : IntegralCoeffsUpToUnitDenominator := by
  intro l _ Ω κ F _ _ _ _ b M N e he hIn a ha hspan
  have hev : ∀ q : Polynomial b.O, q.eval₂ (ArtinSchreierPicard.up b.O) M.t = aeval M.t (q.map b.O.subtype) := fun q => by
    rw [aeval_def, eval₂_map]; rfl
  obtain ⟨g, hga⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hspan
  have hga' : ∑ s, (g s : F) * e s = a := by rw [← hga]; simp [IntermediateField.smul_def]
  by_cases hall : ∀ s, (g s : F) = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [← hga']; simp [hall]
  push Not at hall
  obtain ⟨s1, hs1⟩ := hall
  obtain ⟨i⟩ := ex_i M e hIn s1
  obtain ⟨C0, p, D, s0, hC0, hD, hp0, hrel⟩ := nrm M i (fun s => (g s : F)) (fun s => (g s).2) s1 hs1
  have h2 : aeval M.t (D.map b.O.subtype) * a =
      algebraMap Ω F C0 * ∑ s, aeval M.t ((p s).map b.O.subtype) * e s := by
    rw [← hga', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, hrel s]
  have hC0O : C0 ∈ b.O := by
    by_contra hC
    obtain ⟨j, hj⟩ := Z M e he hIn p s0 hp0
    apply hj
    have hxV := (red_sum M e he p j).1
    have hx : ∑ s, aeval M.t ((p s).map b.O.subtype) * e s =
        algebraMap Ω F C0⁻¹ * (aeval M.t (D.map b.O.subtype) * a) := by
      rw [h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hC0, map_one, one_mul]
    rw [reduction_eq_residueMap M j hxV, residueMap_eq_zero_iff₃]
    show (M.V j).valuation (∑ s, aeval M.t ((p s).map b.O.subtype) * e s) < 1
    rw [hx, map_mul, map_mul]
    have h1 : (M.V j).valuation (algebraMap Ω F C0⁻¹) < 1 := by
      rw [valuation_algebraMap_lt_one_iff_norm, map_inv₀, norm_inv]
      have : 1 < ‖b.j C0‖ := by rw [b.ok.2.2.1] at hC; exact lt_of_not_ge hC
      exact inv_lt_one_of_one_lt₀ this
    have h3 : (M.V j).valuation (aeval M.t (D.map b.O.subtype)) ≤ 1 := by
      rw [← polynomialEvalValuationRing_coe M j]; exact ((M.V j).valuation_le_one_iff _).2 (PolynomialEvalValuationRing M j D).2
    have h4 : (M.V j).valuation a ≤ 1 := ((M.V j).valuation_le_one_iff _).2 (ha j)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' h3 h4)) h1
  refine ⟨fun s => C ⟨C0, hC0O⟩ * p s, D, hD, ?_⟩
  simp only [hev, Polynomial.map_mul, Polynomial.map_C, map_mul, aeval_C]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc]
  rfl

end PadicSections.G.LocalCurveModels
