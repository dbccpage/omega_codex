import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime]

def numeratorSubConst (e α c : Qb p) (K : ℕ) (l : List (Qb p)) : (Qb p)[X] := C e * (X - C α) ^ K - C c * listPolynomial l

variable {e α c β : Qb p} {K M : ℕ} {l : List (Qb p)}

theorem coeff_numeratorSubConst (e α c : Qb p) (hK : l.length < K) : (numeratorSubConst e α c K l).coeff K = e := by
  have hm := (monic_X_sub_C α).pow K
  have hd : ((X - C α) ^ K).natDegree = K := by rw [(monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, mul_one]
  have h1 : ((X - C α) ^ K).coeff K = 1 := by
    have := hm.coeff_natDegree
    rwa [hd] at this
  rw [numeratorSubConst, coeff_sub, coeff_C_mul, coeff_C_mul, h1, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_listPolynomial_le l) hK),
    mul_one, mul_zero, sub_zero]

theorem natDegree_numeratorSubConst_le (e α c : Qb p) (hK : l.length < K) : (numeratorSubConst e α c K l).natDegree ≤ K := by
  have h1 : (C e * (X - C α) ^ K).natDegree ≤ K := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, mul_one]
  have h2 : (C c * listPolynomial l).natDegree ≤ K := (natDegree_C_mul_le _ _).trans ((natDegree_listPolynomial_le l).trans hK.le)
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

theorem numeratorSubConst_ne_zero (he : e ≠ 0) (α c : Qb p) (hK : l.length < K) : numeratorSubConst e α c K l ≠ 0 := fun h0 =>
  he (by rw [← coeff_numeratorSubConst e α c hK, h0, coeff_zero])

variable {B : Type} [Field B] [Algebra (Qb p) B] {ν : AbsoluteValue B ℝ}

theorem aeval_numeratorSubConst (x : B) : aeval x (numeratorSubConst e α c K l)
    = algebraMap _ B e * (x - algebraMap _ B α) ^ K - algebraMap _ B c * normalizedFactorProd x l := by
  simp [numeratorSubConst, aeval_listPolynomial]

theorem discValueCondition_of_mul_normalizedFactorProd_eq (h : NormalizedValueCondition p ν) (hβ0 : β ≠ 0) (hα : ‖α‖ ≤ 1) (hM : 1 ≤ M) {x y : B} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hx : ν x ≤ 1) (hr : ∀ c : Qb p, ρ ≤ ν (x - algebraMap _ B c)) (hsm : ‖β‖ ^ M < ρ ^ l.length)
    (hy : y * normalizedFactorProd x l = algebraMap _ B (β ^ M) * (x - algebraMap _ B α) ^ (l.length + M)) : DiscValueCondition p ν y := by
  have hp : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  have hGge : ρ ^ l.length ≤ ν (normalizedFactorProd x l) := pow_le_val_normalizedFactorProd hρ.le l fun z _ => by
    have := div_le_val_normalizedFactor h hρ hρ1 le_rfl hx hr z
    rwa [div_one] at this
  have hGle : ν (normalizedFactorProd x l) ≤ 1 := by
    have := val_normalizedFactorProd_le_pow h le_rfl hx l
    rwa [one_pow] at this
  have hG0 : 0 < ν (normalizedFactorProd x l) := lt_of_lt_of_le (pow_pos hρ _) hGge
  have hxa : ν (x - algebraMap _ B α) ≤ 1 := (h6_sub h _ _).trans (max_le hx (by rw [h.2]; exact hα))
  have hy1 : ν y < 1 := by
    by_contra hc
    have e1 := congrArg ν hy
    rw [map_mul, map_mul, h.2, norm_pow, map_pow] at e1
    have h2 : ‖β‖ ^ M * ν (x - algebraMap _ B α) ^ (l.length + M) ≤ ‖β‖ ^ M :=
      mul_le_of_le_one_right (pow_nonneg hp.le _) (pow_le_one₀ (ν.nonneg _) hxa)
    have h3 : ν (normalizedFactorProd x l) ≤ ν y * ν (normalizedFactorProd x l) := le_mul_of_one_le_left hG0.le (not_lt.1 hc)
    linarith
  refine ⟨hy1, ‖β‖ ^ M * ρ ^ (l.length + M), h, hy1.le, mul_pos (pow_pos hp _) (pow_pos hρ _), fun c => ?_⟩
  have hK : l.length < l.length + M := by omega
  have e2 : (y - algebraMap _ B c) * normalizedFactorProd x l = aeval x (numeratorSubConst (β ^ M) α c (l.length + M) l) := by
    rw [aeval_numeratorSubConst, sub_mul, hy]
  have h4 := norm_coeff_mul_pow_le_abs_aeval₂ h hρ hρ1 le_rfl hx hr (numeratorSubConst_ne_zero (pow_ne_zero M hβ0) α c hK) (l.length + M)
  rw [coeff_numeratorSubConst _ _ _ hK, div_one, ← e2, map_mul, norm_pow] at h4
  have h5 : ρ ^ (l.length + M) ≤ ρ ^ (numeratorSubConst (β ^ M) α c (l.length + M) l).natDegree :=
    pow_le_pow_of_le_one hρ.le hρ1 (natDegree_numeratorSubConst_le _ _ _ hK)
  calc ‖β‖ ^ M * ρ ^ (l.length + M) ≤ ‖β‖ ^ M * ρ ^ (numeratorSubConst (β ^ M) α c (l.length + M) l).natDegree :=
        mul_le_mul_of_nonneg_left h5 (pow_nonneg hp.le _)
    _ ≤ ν (y - algebraMap _ B c) * ν (normalizedFactorProd x l) := h4
    _ ≤ ν (y - algebraMap _ B c) := mul_le_of_le_one_right (ν.nonneg _) hGle

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {V : ValuationSubring F}
variable {α β : Qb p} {M : ℕ} {l : List (Qb p)} {x y : F}

theorem notMem_of_mul_normalizedFactorProd_eq (hV : IsPlaceTrivialOnConstants (Qb p) V) (hβ0 : β ≠ 0) (hM : 1 ≤ M)
    (hy : y * normalizedFactorProd x l = algebraMap _ F (β ^ M) * (x - algebraMap _ F α) ^ (l.length + M)) (hx : x ∉ V) : y ∉ V := by
  have ht : 1 < V.valuation x := not_le.1 fun hc => hx ((V.valuation_le_one_iff x).1 hc)
  have hs : ∀ z : Qb p, V.valuation (x - algebraMap _ F z) = V.valuation x := fun z => by
    rw [sub_eq_add_neg]
    refine Valuation.map_add_eq_of_lt_left _ ?_
    rw [Valuation.map_neg]
    exact lt_of_le_of_lt ((V.valuation_le_one_iff _).2 (place_algebraMap_mem₂ hV z)) ht
  have hG : V.valuation (normalizedFactorProd x l) = V.valuation x ^ l.length := by
    clear hy
    induction l with
    | nil => simp [normalizedFactorProd_nil]
    | cons z t ih => rw [normalizedFactorProd_cons, map_mul, ih, normalizedFactor, map_mul, place_valuation_algebraMap_eq_one₄ hV (centreScale_ne_zero z), one_mul, hs, List.length_cons, pow_succ']
  have e1 := congrArg V.valuation hy
  rw [map_mul, map_mul, place_valuation_algebraMap_eq_one₄ hV (pow_ne_zero M hβ0), one_mul, map_pow, hs, hG, pow_add, mul_comm (V.valuation x ^ l.length)] at e1
  have h0 : V.valuation x ^ l.length ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one ht))
  have e2 := mul_right_cancel₀ h0 e1
  intro hyV
  have := (V.valuation_le_one_iff y).2 hyV
  rw [e2] at this
  exact absurd this (not_le.2 (one_lt_pow₀ ht (by omega)))

theorem normalizedFactorProd_mem_valuationSubring (hV : IsPlaceTrivialOnConstants (Qb p) V) (hx : x ∈ V) (l : List (Qb p)) : normalizedFactorProd x l ∈ V := by
  rw [← aeval_listPolynomial]; exact place_aeval_mem₂ hV hx _

theorem valuation_sub_lt_one_of_mul_normalizedFactorProd_eq (hV : IsPlaceTrivialOnConstants (Qb p) V) (hβ0 : β ≠ 0) (hM : 1 ≤ M)
    (hy : y * normalizedFactorProd x l = algebraMap _ F (β ^ M) * (x - algebraMap _ F α) ^ (l.length + M)) (h : V.valuation y < 1) :
    V.valuation (x - algebraMap _ F α) < 1 := by
  have hx : x ∈ V := by
    by_contra hc
    exact notMem_of_mul_normalizedFactorProd_eq hV hβ0 hM hy hc ((V.valuation_le_one_iff y).1 h.le)
  have e1 := congrArg V.valuation hy
  rw [map_mul, map_mul, place_valuation_algebraMap_eq_one₄ hV (pow_ne_zero M hβ0), one_mul, map_pow] at e1
  have h2 : V.valuation y * V.valuation (normalizedFactorProd x l) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (normalizedFactorProd_mem_valuationSubring hV hx l))) h
  by_contra hc
  rw [e1] at h2
  exact absurd (one_le_pow₀ (not_lt.1 hc)) (not_le.2 h2)

theorem exists_point_notMem_of_mul_normalizedFactorProd_eq (hV : IsPlaceTrivialOnConstants (Qb p) V) (tx : Transcendental (Qb p) x) (hβ0 : β ≠ 0) (hβ : ‖β‖ < 1) (hM : 1 ≤ M) (hα : ‖α‖ ≤ 1)
    (hl : ∀ z ∈ l, 1 ≤ ‖α - z‖)
    (hy : y * normalizedFactorProd x l = algebraMap _ F (β ^ M) * (x - algebraMap _ F α) ^ (l.length + M)) {a : Qb p} (ha : ‖a‖ ≤ 1)
    (h : V.valuation (y - algebraMap _ F a) < 1) :
    ∃ z : Qb p, ‖z‖ ≤ ‖β‖⁻¹ ∧ V.valuation (x - algebraMap _ F z) < 1 ∧ z ∉ l := by
  have hK : l.length < l.length + M := by omega
  have hx : x ∈ V := by
    by_contra hc
    exact notMem_of_mul_normalizedFactorProd_eq hV hβ0 hM hy hc (place_mem_of_valuation_sub_const_lt_one hV h)
  have e2 : (y - algebraMap _ F a) * normalizedFactorProd x l = aeval x (numeratorSubConst (β ^ M) α a (l.length + M) l) := by
    rw [aeval_numeratorSubConst, sub_mul, hy]
  have hQ : V.valuation (aeval x (numeratorSubConst (β ^ M) α a (l.length + M) l)) < 1 := by
    rw [← e2, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (normalizedFactorProd_mem_valuationSubring hV hx l))) h
  have hQ0 : aeval x (numeratorSubConst (β ^ M) α a (l.length + M) l) ≠ 0 := fun h0 =>
    numeratorSubConst_ne_zero (pow_ne_zero M hβ0) α a hK ((transcendental_iff.1 tx) _ h0)
  obtain ⟨z, hz, hzV⟩ : ∃ z, (numeratorSubConst (β ^ M) α a (l.length + M) l).IsRoot z ∧ V.valuation (x - algebraMap _ F z) < 1 := by
    by_contra hno
    have := aeval_induction_on_roots (u := x) (numeratorSubConst (β ^ M) α a (l.length + M) l) (fun b => b = 0 ∨ V.valuation b = 1)
      (fun a b ha hb => by
        rcases ha with rfl | ha
        · left; rw [zero_mul]
        rcases hb with rfl | hb
        · left; rw [mul_zero]
        · right; rw [map_mul, ha, hb, one_mul])
      (fun c => by
        by_cases hc : c = 0
        · left; rw [hc, map_zero]
        · right; exact place_valuation_algebraMap_eq_one₄ hV hc)
      (fun z hz => Or.inr (le_antisymm ((V.valuation_le_one_iff _).2 (V.sub_mem hx (place_algebraMap_mem₂ hV z)))
        (not_lt.1 fun hlt => hno ⟨z, hz, hlt⟩)))
    rcases this with h0 | h1
    · exact hQ0 h0
    · exact absurd h1 hQ.ne
  have hev : β ^ M * (z - α) ^ (l.length + M) = a * normalizedFactorProd z l := by
    have h0 : aeval z (numeratorSubConst (β ^ M) α a (l.length + M) l) = 0 := by rw [coe_aeval_eq_eval]; exact hz
    rw [aeval_numeratorSubConst, sub_eq_zero] at h0
    exact h0
  refine ⟨z, ?_, hzV, fun hzl => ?_⟩
  · by_contra hc
    have h1 := val_normalizedFactorProd_lt_of_inv_norm_lt (l := l) (padic_norm_normalized (p := p)) hβ0 hβ hM hα (x := z) (not_le.1 hc)
    have h2 := congrArg norm hev
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at h2
    have h3 : ‖a‖ * ‖normalizedFactorProd z l‖ ≤ ‖normalizedFactorProd z l‖ := mul_le_of_le_one_left (norm_nonneg _) ha
    have h4 : ‖normalizedFactorProd z l‖ < ‖β‖ ^ M * ‖z - α‖ ^ (l.length + M) := h1
    linarith
  · have hG0 : normalizedFactorProd z l = 0 := by
      rw [normalizedFactorProd]
      refine List.prod_eq_zero (List.mem_map.2 ⟨z, hzl, ?_⟩)
      simp [normalizedFactor]
    rw [hG0, mul_zero] at hev
    have hza : z - α = 0 := by
      rcases mul_eq_zero.1 hev with h0 | h0
      · exact absurd h0 (pow_ne_zero M hβ0)
      · exact pow_eq_zero_iff (by omega) |>.1 h0
    have := hl z hzl
    rw [← norm_neg, neg_sub, hza, norm_zero] at this
    linarith

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
