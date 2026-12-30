import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.PointAtInfinity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem localEquationAuxiliaryA_of (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hRs : ResidueStatement) (hRa : PlaceDivisorFifthStatement) : LocalEquationAuxiliaryA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L X φ hX hφL hpole
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  obtain ⟨Δ⟩ := derivationStatement_holds p K k Ω hp hU C hC
  obtain ⟨γ, hγ⟩ := localEquationExistence₂_of p K k Ω hp hU C hC L X hX
  have hne : ∀ V, γ V ≠ 0 := by
    intro V h0
    obtain ⟨t, ht⟩ := hun V
    have := (hγ V).2 t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm
  have hDe := hDe2 p K k Ω hp hU C hC Δ
  have hdrL : ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L := (hDe.2.2.2 L).2
  have hder : DerOn (C.FunctionSubfieldOver L) (⇑Δ.dr) := fun a ha b _ =>
    ⟨hdrL a ha, map_add _ a b, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  have hKp : ∀ V : C.CurvePlace₂, V ≠ C.inf → ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → ∀ t, B.IsUnif V t →
      V.1.valuation (Δ.dr f) ≤ V.1.valuation t ^ (-(Δ.K₀ V)) := by
    intro V _ f _ hfV t ht
    have h1 := deriv_div_deriv_uniformizer_mem_place hDe2 hp hU hC Δ ht hfV
    have hd0 := derivation_uniformizer_ne_zero₂ Δ ht
    have e : Δ.dr f = Δ.dr f / Δ.dr t * Δ.dr t := by field_simp
    rw [e, map_mul, Δ.hK V t ht]
    exact mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 h1)
  have hXK : X + Δ.K₀ ∈ RationallySpannedDivisors C L := by
    obtain ⟨G, hG, -⟩ := hRa p K k Ω hp hU C hC L
    exact (hG _).1 (G.add_mem ((hG X).2 hX) ((hG _).2 (hDe.2.2.2 L).1))
  obtain ⟨ψ, hψL, hψ⟩ := exists_rational_approx_logDeriv hRs hp hU hC Δ L Δ.dr hder Δ.K₀ hKp X hX hXK γ hγ
  have hloc : ∀ V, V ≠ C.inf → φ ∈ V.1 → Δ.rs V (φ * ψ) = (X V : Ω) * C.vl V φ := by
    intro V hV hφV
    obtain ⟨t, ht⟩ := hun V
    have e : φ * ψ = φ * Δ.dl (γ V) - φ * (Δ.dl (γ V) - ψ) := by ring
    rw [e, residue_sub₂ hp hU hC Δ V,
      residue_mul_logDeriv_eq_order_mul_value hDe2 hCa0 hp hU hC Δ ht hφV (hne V) (X V) ((hγ V).2 t ht)]
    suffices Δ.rs V (φ * (Δ.dl (γ V) - ψ)) = 0 by rw [this, sub_zero]
    rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V _).2 t ht]
    refine coeff_one_eq_zero_of_mem_place hp hU hC ht ?_
    refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
    have h1 : V.1.valuation (Δ.dl (γ V) - ψ) ≤ V.1.valuation t ^ (-(Δ.K₀ V)) := hψ V hV t ht
    have hc : V.1.valuation t ^ (-(Δ.K₀ V)) ≠ 0 := zpow_ne_zero _ (B.Voc_unif_ne_zero V ht)
    have h2 : V.1.valuation φ * V.1.valuation (Δ.dl (γ V) - ψ) ≤ V.1.valuation t ^ (-(Δ.K₀ V)) :=
      (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 hφV)).trans h1
    rw [map_div₀, map_mul, Δ.hK V t ht, div_eq_mul_inv]
    calc V.1.valuation φ * V.1.valuation (Δ.dl (γ V) - ψ) * (V.1.valuation t ^ (-(Δ.K₀ V)))⁻¹
        ≤ V.1.valuation t ^ (-(Δ.K₀ V)) * (V.1.valuation t ^ (-(Δ.K₀ V)))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc
  obtain ⟨P, hP⟩ : ∃ P : Finset C.CurvePlace₂, ∀ V ∉ P, φ ∈ V.1 := by
    by_cases h0 : φ = 0
    · exact ⟨∅, fun V _ => by rw [h0]; exact V.1.zero_mem⟩
    · obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hF φ h0
      refine ⟨E.support, fun V hV => ?_⟩
      obtain ⟨t, ht⟩ := hun V
      have hE0 : E V = 0 := by simpa [Finsupp.mem_support_iff] using hV
      refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
      rw [hE V t ht, hE0, zpow_zero]
  let S := insert C.inf (X.support ∪ P)
  have hres : ∑ V ∈ S, Δ.rs V (φ * ψ) = 0 := by
    rw [← (hRs p K k Ω hp hU C hC Δ).1 (φ * ψ)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro V hV
    by_contra hVS
    apply hV
    have hVi : V ≠ C.inf := fun e => hVS (by rw [e]; exact Finset.mem_insert_self _ _)
    have hXV : X V = 0 := by
      by_contra h'
      exact hVS (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h')))
    have hφV : φ ∈ V.1 :=
      hP V (fun h => hVS (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
    show Δ.rs V (φ * ψ) = 0
    rw [hloc V hVi hφV, hXV, Int.cast_zero, zero_mul]
  have e1 : ∑ V ∈ X.support, (X V : Ω) * C.vl V φ = ∑ V ∈ S, (X V : Ω) * C.vl V φ := by
    refine Finset.sum_subset
      (fun V hV => Finset.mem_insert_of_mem (Finset.mem_union_left _ hV)) (fun V _ hV => ?_)
    have : X V = 0 := by simpa [Finsupp.mem_support_iff] using hV
    rw [this, Int.cast_zero, zero_mul]
  rw [e1]
  have e2 : ∑ V ∈ S, (X V : Ω) * C.vl V φ =
      ∑ V ∈ S, ((X V : Ω) * C.vl V φ - Δ.rs V (φ * ψ)) := by
    rw [Finset.sum_sub_distrib, hres, sub_zero]
  rw [e2]
  refine sum_mem (fun V _ => ?_)
  by_cases hc : V ≠ C.inf ∧ φ ∈ V.1
  · rw [hloc V hc.1 hc.2, sub_self]; exact L.zero_mem
  · have hPt : C.IsRationalPointOver L V := by
      by_cases hVi : V = C.inf
      · rw [hVi]; exact rationalPoint_infinity hp hU hC L
      · exact (hpole V (fun h => hc ⟨hVi, h⟩)).1
    refine L.sub_mem ?_ (residue_mem_of_rationalPoint₂ hDe2 hCa0 hp hU hC Δ L hPt (Subfield.mul_mem _ hφL hψL))
    by_cases hφV : φ ∈ V.1
    · obtain ⟨a, haL, ha⟩ := hPt.2 φ hφL hφV
      rw [curve_vl_eq_of_valuation_sub_lt_one ha]
      exact L.mul_mem (intCast_mem L (X V)) haL
    · have : X V = 0 := by simpa [Finsupp.mem_support_iff] using (hpole V hφV).2
      rw [this, Int.cast_zero, zero_mul]; exact L.zero_mem

end PadicSections.G.Mv
