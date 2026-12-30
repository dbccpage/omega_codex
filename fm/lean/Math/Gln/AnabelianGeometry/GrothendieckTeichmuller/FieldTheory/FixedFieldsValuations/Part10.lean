import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (V : ValuationSubring L)
  (φ : K →+* V) (hφ : ∀ c, (φ c : L) = algebraMap K L c)
include hφ

private lemma coe_eval_map_eq_aeval (p : K[X]) (x : V) : (((p.map φ).eval x : V) : L) = aeval (x : L) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [hφ, aeval_monomial]

private lemma valuation_aeval_sub_eval_lt_one₄ (p : K[X]) (x : V) (c : K)
    (h : V.valuation ((x : L) - algebraMap K L c) < 1) :
    V.valuation (aeval (x : L) p - algebraMap K L (p.eval c)) < 1 := by
  obtain ⟨z, hz⟩ := evalSubFactor (p.map φ) x (φ c)
  have e := congrArg (fun y : V => (y : L)) hz
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, coe_eval_map_eq_aeval V φ hφ, hφ,
    aeval_algebraMap_apply, coe_aeval_eq_eval] at e
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.valuation_le_one z)) h

private lemma valuation_aeval_derivative_lt_one (p : K[X]) (x y : V) (hy : (y : L) ≠ 0) (hv : V.valuation (y : L) < 1)
    (h : aeval ((x : L) + y) p = aeval (x : L) p) :
    V.valuation (aeval (x : L) (derivative p)) < 1 := by
  obtain ⟨z, hz⟩ := binomExpansion (p.map φ) x y
  have e := congrArg (fun y : V => (y : L)) hz
  simp only [derivative_map, AddMemClass.coe_add, MulMemClass.coe_mul, coe_eval_map_eq_aeval V φ hφ,
    SubmonoidClass.coe_pow, h] at e
  have e2 : aeval (x : L) (derivative p) = ((-z : V) : L) * y := by
    apply mul_right_cancel₀ hy
    simp only [NegMemClass.coe_neg]
    linear_combination -e
  rw [e2, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.valuation_le_one _)) hv

private lemma eq_zero_of_valuation_algebraMap_lt_one₄ (c : K) (h : V.valuation (algebraMap K L c) < 1) : c = 0 := by
  by_contra hc
  have := (V.valuation_eq_one_iff (φ c)).1 ((IsUnit.mk0 c hc).map φ)
  rw [hφ] at this
  exact h.ne this

private lemma mem_valuationSubring_of_aeval_mem (p : K[X]) (hp : 0 < p.degree) (w : L) (ht : aeval w p ∈ V) : w ∈ V := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hm : (p * C p.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hp0
  have hc : (algebraMap V L).comp φ = algebraMap K L := RingHom.ext hφ
  have hi : IsIntegral V w := by
    refine ⟨(p * C p.leadingCoeff⁻¹).map φ - C (⟨_, ht⟩ * φ p.leadingCoeff⁻¹), ?_, ?_⟩
    · apply (hm.map φ).sub_of_left
      rw [degree_map, degree_mul_leadingCoeff_inv _ hp0]
      exact lt_of_le_of_lt degree_C_le hp
    · rw [eval₂_sub, eval₂_map, hc, eval₂_C, eval₂_mul, eval₂_C, map_mul, ← hφ, ← aeval_def]
      exact sub_self _
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact y.2
end

theorem b2_fix1_of (v2 : ValuationLemmaSecond) (v3 : ResidueFieldAtPointEqAlgClosure) (v4 : ValuationLemmaFourth) : FixedFieldLemmaFirst := by
  intro h w V a hw hcr hG h0 h1 ha
  have ht : tt ∈ V := (V.valuation_le_one_iff _).1 h0.le
  let φ : Qb →+* V := (algebraMap Qb RatFuncClosure₂).codRestrict V hG
  have hφ : ∀ c, (φ c : RatFuncClosure₂) = algebraMap Qb RatFuncClosure₂ c := fun _ => rfl
  have key : ∀ c : Qb, (derivative h).eval c = 0 →
      ¬ V.valuation (tt - algebraMap Qb RatFuncClosure₂ (h.eval c)) < 1 := by
    intro c hc hl
    rcases hcr c hc with e | e
    · rw [e, map_zero, sub_zero] at hl
      exact hl.ne h0
    · rw [e, map_one, Valuation.map_sub_swap] at hl
      exact hl.ne h1
  have hd : 0 < h.degree := by
    by_contra hd
    have e := eq_C_of_degree_le_zero (not_lt.1 hd)
    refine key 0 (by rw [e]; simp) ?_
    rw [← hw, e]; simp
  have hwV : w ∈ V := mem_valuationSubring_of_aeval_mem V φ hφ h hd w (hw ▸ ht)
  have hy := ha w hwV
  by_contra hne
  have hy0 : a.1 w - w ≠ 0 := sub_ne_zero.2 hne
  rcases v2 V hG ht with rfl | ⟨b, hb⟩
  · have i := ((⊤ : ValuationSubring RatFuncClosure₂).valuation_le_one_iff (a.1 w - w)⁻¹).2 trivial
    have := lt_of_le_of_lt (mul_le_of_le_one_left' i) hy
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one] at this
    exact lt_irrefl _ this
  · obtain ⟨c, hc⟩ := v3 V b hG hb w hwV
    have hae : ∀ p : Qb[X], aeval (a.1 w) p = a.1 (aeval w p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n c =>
        have : a.1 (algebraMap Qb RatFuncClosure₂ c) = algebraMap Qb RatFuncClosure₂ c := a.2 c
        simp only [aeval_monomial, map_mul, map_pow, this]
    have hat : a.1 tt = tt := a.1.commutes _
    have d1 := valuation_aeval_derivative_lt_one V φ hφ h ⟨w, hwV⟩ ⟨a.1 w - w, (V.valuation_le_one_iff _).1 hy.le⟩ hy0 hy
      (by simp only [add_sub_cancel, hae, hw, hat])
    have d2 := valuation_aeval_sub_eval_lt_one₄ V φ hφ (derivative h) ⟨w, hwV⟩ c hc
    have d3 := valuation_aeval_sub_eval_lt_one₄ V φ hφ h ⟨w, hwV⟩ c hc
    have d4 := V.valuation.map_sub_lt d1 d2
    rw [sub_sub_cancel] at d4
    refine key c (eq_zero_of_valuation_algebraMap_lt_one₄ V φ hφ _ d4) ?_
    rw [← hw]; exact d3

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
