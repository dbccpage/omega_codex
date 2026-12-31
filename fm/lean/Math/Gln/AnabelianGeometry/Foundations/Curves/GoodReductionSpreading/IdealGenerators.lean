import Mathlib

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open MvPolynomial Filter

def AlmostAllValuationSubrings (E : Type) [Field E] : Filter (ValuationSubring E) where
  sets := {U | ∃ Z : Finset E, ∀ u : ValuationSubring E, (∀ z ∈ Z, z ∈ u) → u ∈ U}
  univ_sets := ⟨∅, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨Z, h⟩ hs => ⟨Z, fun u hu => hs (h u hu)⟩
  inter_sets := fun ⟨Z, h⟩ ⟨Z', h'⟩ => by
    classical
    exact ⟨Z ∪ Z', fun u hu => ⟨h u fun z hz => hu z (Finset.mem_union_left _ hz),
      h' u fun z hz => hu z (Finset.mem_union_right _ hz)⟩⟩

variable {E : Type} [Field E] {σ : Type}

def IntegralCoeffPolynomials (σ : Type) (O : ValuationSubring E) : Subring (MvPolynomial σ E) :=
  (MvPolynomial.map (σ := σ) O.subtype).range

theorem coeff_mem_of_mem_integralCoeffPolynomials {O : ValuationSubring E} {p : MvPolynomial σ E} (h : p ∈ IntegralCoeffPolynomials σ O)
    (d : σ →₀ ℕ) : p.coeff d ∈ O := by
  obtain ⟨q, rfl⟩ := h
  rw [coeff_map]; exact (q.coeff d).2

theorem monomial_mem_integralCoeffPolynomials {O : ValuationSubring E} (d : σ →₀ ℕ) {c : E} (hc : c ∈ O) :
    monomial d c ∈ IntegralCoeffPolynomials σ O := ⟨monomial d ⟨c, hc⟩, by rw [map_monomial]; rfl⟩

theorem almostAllValuationSubrings_int (p : MvPolynomial σ E) : ∀ᶠ O in AlmostAllValuationSubrings E, p ∈ IntegralCoeffPolynomials σ O := by
  refine ⟨p.coeffs, fun u hu => ?_⟩
  show p ∈ IntegralCoeffPolynomials σ u
  rw [p.as_sum]
  exact Subring.sum_mem _ fun d hd => monomial_mem_integralCoeffPolynomials d (hu _ (coeff_mem_coeffs d (mem_support_iff.1 hd)))

theorem eval_coe_map_subtype {O : ValuationSubring E} (q : MvPolynomial σ O) (z : σ → O) :
    eval (fun i => (z i : E)) (MvPolynomial.map O.subtype q) = (eval z q : O) := by
  rw [eval_map]
  exact (eval₂_comp O.subtype z q).symm

theorem valuation_eval_le_one_of_mem_integralCoeffPolynomials {O : ValuationSubring E} {p : MvPolynomial σ E} (h : p ∈ IntegralCoeffPolynomials σ O)
    (z : σ → O) : O.valuation (eval (fun i => (z i : E)) p) ≤ 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [eval_coe_map_subtype]; exact O.valuation_le_one _

theorem eventually_valuation_eval_lt_one_of_mem_span (J : Set (MvPolynomial σ E)) (p : MvPolynomial σ E) (hp : p ∈ Ideal.span J) :
    ∀ᶠ O : ValuationSubring E in AlmostAllValuationSubrings E, ∀ z : σ → O,
      (∀ P ∈ J, O.valuation (eval (fun i => (z i : E)) P) < 1) →
      O.valuation (eval (fun i => (z i : E)) p) < 1 := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact Eventually.of_forall fun O z h => h x hx
  | zero => exact Eventually.of_forall fun O z h => by simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with O hx hy z h
    rw [map_add]
    exact Valuation.map_add_lt _ (hx z h) (hy z h)
  | smul a x _ hx =>
    filter_upwards [hx, almostAllValuationSubrings_int a] with O hx ha z h
    rw [smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left' (valuation_eval_le_one_of_mem_integralCoeffPolynomials ha z)).trans_lt (hx z h)

theorem eventually_forall_mem_span_valuation_eval_lt_one {m : ℕ} (J : Set (MvPolynomial (Fin m) E)) :
    ∀ᶠ O : ValuationSubring E in AlmostAllValuationSubrings E, ∀ z : Fin m → O,
      (∀ P ∈ J, O.valuation (eval (fun i => (z i : E)) P) < 1) →
      ∀ p ∈ Ideal.span J, p ∈ IntegralCoeffPolynomials (Fin m) O →
      O.valuation (eval (fun i => (z i : E)) p) < 1 := by
  classical
  let o : MonomialOrder (Fin m) := MonomialOrder.lex
  let U : Set (Fin m →₀ ℕ) := {d | ∃ b ∈ Ideal.span J, o.leadingCoeff b = 1 ∧ o.degree b = d}
  have hfin : {d | Minimal (· ∈ U) d}.Finite :=
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  have hb : ∀ d ∈ {d | Minimal (· ∈ U) d}, ∀ᶠ O : ValuationSubring E in AlmostAllValuationSubrings E,
      ∃ b ∈ Ideal.span J, o.leadingCoeff b = 1 ∧ o.degree b = d ∧ b ∈ IntegralCoeffPolynomials (Fin m) O ∧
      ∀ z : Fin m → O, (∀ P ∈ J, O.valuation (eval (fun i => (z i : E)) P) < 1) →
        O.valuation (eval (fun i => (z i : E)) b) < 1 := by
    intro d hd
    obtain ⟨b, h1, h2, h3⟩ := hd.prop
    filter_upwards [eventually_valuation_eval_lt_one_of_mem_span J b h1, almostAllValuationSubrings_int b] with O h4 h5
    exact ⟨b, h1, h2, h3, h5, h4⟩
  filter_upwards [(eventually_all_finite hfin).2 hb] with O hO z hz p
  induction hd : o.toSyn (o.degree p) using WellFoundedLT.induction generalizing p with
  | ind s ih =>
  intro hp hpi
  by_cases h0 : p = 0
  · simp [h0]
  have hl : o.leadingCoeff p ≠ 0 := o.leadingCoeff_ne_zero_iff.2 h0
  have hU : o.degree p ∈ U := by
    have hr : IsRegular (o.leadingCoeff p)⁻¹ := (IsUnit.mk0 _ (inv_ne_zero hl)).isRegular
    have e := o.degree_smul_of_isRegular hr (f := p)
    refine ⟨(o.leadingCoeff p)⁻¹ • p, ?_, ?_, e⟩
    · rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hp
    · rw [MonomialOrder.leadingCoeff, e, coeff_smul]; exact inv_mul_cancel₀ hl
  obtain ⟨d, hdle, hdm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) _ hU
  obtain ⟨b, h1, h2, rfl, h4, h5⟩ := hO d hdm
  have hbv := h5 z hz
  by_cases hd0 : o.degree p = 0
  · exfalso
    rw [hd0] at hdle
    rw [o.eq_C_of_degree_eq_zero (le_zero_iff.1 hdle), h2] at hbv
    simp at hbv
  have hu : IsUnit (o.leadingCoeff b) := h2 ▸ isUnit_one
  have hlt := o.degree_reduce_lt hu hdle hd0
  have hu1 : ((hu.unit⁻¹ : Eˣ) : E) = 1 := by simp [h2]
  rw [MonomialOrder.reduce, hu1, one_mul] at hlt
  have hm : monomial (o.degree p - o.degree b) (o.leadingCoeff p) ∈ IntegralCoeffPolynomials (Fin m) O :=
    monomial_mem_integralCoeffPolynomials _ (coeff_mem_of_mem_integralCoeffPolynomials hpi _)
  have h6 := ih _ (hd ▸ hlt) _ rfl (sub_mem hp (Ideal.mul_mem_left _ _ h1)) (sub_mem hpi (mul_mem hm h4))
  have h7 : O.valuation (eval (fun i => (z i : E))
      (monomial (o.degree p - o.degree b) (o.leadingCoeff p) * b)) < 1 := by
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' (valuation_eval_le_one_of_mem_integralCoeffPolynomials hm z)).trans_lt hbv
  have := Valuation.map_add_lt _ h6 h7
  rwa [← map_add, sub_add_cancel] at this

end PadicSections.G.FunctionFieldLanglands
