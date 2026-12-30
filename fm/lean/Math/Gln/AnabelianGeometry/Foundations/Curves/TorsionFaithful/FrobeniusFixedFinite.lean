import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.FixedPlacesBound
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem not_valuation_const_lt_one (V : HPlace k F) {d : k} (hd : d ≠ 0)
    (h : V.1.valuation (algebraMap k F d) < 1) : False := by
  have hd' : algebraMap k F d ≠ 0 := (map_ne_zero_iff _ (algebraMap k F).injective).2 hd
  have e1 : V.1.valuation (algebraMap k F d) * V.1.valuation (algebraMap k F d)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hd', map_one]
  have h3 : V.1.valuation (algebraMap k F d)⁻¹ ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (by rw [← map_inv₀]; exact V.2.1 _)
  have h4 := lt_of_le_of_lt (mul_le_of_le_one_right' h3) h
  rw [e1] at h4
  exact lt_irrefl _ h4

theorem finite_frobenius_fixed_places {q : ℕ} [IsAlgClosed k] (hq : q.Prime) (hF : IsFunField k F)
    (m : FrobeniusModel q k F) : {V : HPlace k F | HPlace.push m.pi V = V}.Finite := by
  classical
  obtain ⟨x, hx, hxr⟩ : ∃ x : F, m.pi.σ x = x ∧ x ∉ Set.range (algebraMap k F) := by
    by_contra hcon
    push Not at hcon
    have hle : IntermediateField.adjoin k {x : F | m.pi.σ x = x} ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.mem_bot.2 (hcon x hx)
    obtain ⟨z, hz, -⟩ := hF.2.1
    have hz' : z ∈ (⊥ : IntermediateField k F) := hle (by rw [m.gen]; exact IntermediateField.mem_top)
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hz'
    exact hz (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := fun e => hxr ⟨0, by rw [e, map_zero]⟩
  have hQ : 1 < q ^ m.s := Nat.one_lt_pow m.s_pos.ne' hq.one_lt
  have hP : (Polynomial.X ^ (q ^ m.s) - Polynomial.X : Polynomial k) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero k hQ
  have hC : {c : k | c ^ (q ^ m.s) = c}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hP).subset fun c hc => by
      simp only [Set.mem_ofPred_eq] at hc ⊢
      simp [Polynomial.IsRoot, hc]
  refine ((nonzeroFunctionZerosFinite_holds k F hF x⁻¹ (inv_ne_zero hx0)).union
    (hC.biUnion fun c _ => nonzeroFunctionZerosFinite_holds k F hF (x - algebraMap k F c)
      (sub_ne_zero.2 fun e => hxr ⟨c, e.symm⟩))).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_cases hxV : x ∈ V.1
  · obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hF V hxV
    right
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨c, ?_, hc⟩
    have h1 : V.1.valuation (m.pi.σ (x - algebraMap k F c)) < 1 := (valuation_map_lt_one_iff_of_push_eq m.pi V hV _).2 hc
    rw [map_sub, hx, m.const] at h1
    by_contra hne
    apply not_valuation_const_lt_one V (sub_ne_zero.2 hne)
    have e : algebraMap k F (c ^ (q ^ m.s) - c) =
        (x - algebraMap k F c) - (x - algebraMap k F (c ^ (q ^ m.s))) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc h1)
  · left
    simp only [Set.mem_ofPred_eq]
    have h1 : ¬ V.1.valuation x ≤ 1 := fun h => hxV ((V.1.valuation_le_one_iff _).1 h)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)

end

end G
end PadicSections
