import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.ValueAtPoint

noncomputable section

namespace PadicSections
namespace G
namespace PlaceZerosFinite

open B

theorem val_lt_one_iff {E : Type} [Field E] (V : ValuationSubring E) {a : E} (ha : a ≠ 0) :
    V.valuation a < 1 ↔ a⁻¹ ∉ V := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  constructor
  · intro h; exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, h⟩
  · intro h; exact (one_lt_inv_iff₀.1 h).2

theorem zeros_finite {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunField k L) {f : L} (hf : f ≠ 0) :
    {V : HPlace k L | V.1.valuation f < 1}.Finite := by
  obtain ⟨-, hU, hD, -, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨D, hDf⟩ := hD f hf
  refine (D.support.finite_toSet).subset ?_
  intro V hV
  obtain ⟨t, ht⟩ := hU V
  have h := hDf V t ht
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, zpow_zero] at h
  rw [Set.mem_ofPred_eq, h] at hV
  exact lt_irrefl _ hV

theorem res_exists {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunField k L) (V : HPlace k L) {a : L} (ha : a ∈ V.1) :
    ∃ c : k, V.1.valuation (a - algebraMap k L c) < 1 := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L hL
  exact PadicSections.K.RDiscC4_res (hdeg V) ha

theorem roots_finite {k : Type} [Field k] {N : ℕ} (hN : N ≠ 1) : {c : k | c ^ N = c}.Finite := by
  have hp : (Polynomial.X ^ N - Polynomial.X : Polynomial k) ≠ 0 := by
    intro h
    have := congrArg (fun p => Polynomial.coeff p 1) h
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
    split_ifs at this with h1
    · exact hN h1.symm
    · simp at this
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  simp [Polynomial.IsRoot, hc]

end PlaceZerosFinite
end G
end PadicSections
