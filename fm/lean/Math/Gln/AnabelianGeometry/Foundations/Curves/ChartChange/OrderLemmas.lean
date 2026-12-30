import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.CoordinateRegularityStatement
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointDescent
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace DivisorOfZerosDegree
section H
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem adj_inv (f : L) : k⟮f⁻¹⟯ = k⟮f⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k f)
  · rw [adjoin_simple_le_iff]
    have h := inv_mem (mem_adjoin_simple_self k f⁻¹)
    rwa [inv_inv] at h

theorem adj_sub (f : L) (c : k) : k⟮f - algebraMap k L c⟯ = k⟮f⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact sub_mem (mem_adjoin_simple_self k f) (IntermediateField.algebraMap_mem _ c)
  · rw [adjoin_simple_le_iff]
    have h := add_mem (mem_adjoin_simple_self k (f - algebraMap k L c)) (IntermediateField.algebraMap_mem k⟮f - algebraMap k L c⟯ c)
    rwa [sub_add_cancel] at h

theorem tr_inv {f : L} (h : Transcendental k f) : Transcendental k f⁻¹ := fun h' => h (IsAlgebraic.inv_iff.1 h')

theorem tr_sub {f : L} (h : Transcendental k f) (c : k) : Transcendental k (f - algebraMap k L c) := by
  have := h.aeval (Polynomial.X - Polynomial.C c) (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
  simpa using this

theorem finrank_adjoin_eq_deg_zeros [IsAlgClosed k] (hL : IsFunField k L) {f : L} (htr : Transcendental k f) {D : HDiv k L}
    (hD : IsDivOf k L f D) :
    (Module.finrank k⟮f⟯ L : ℤ) = D.support.sum (fun V => max (D V) 0) := by
  have h := PadicSections.G.degreeEqPoleDivisorDegree_holds k L hL f⁻¹ (-D) (tr_inv htr) (PadicSections.V.isDivOf_inv₁₇ hD)
  have e : IntermediateField.adjoin k {f⁻¹} = k⟮f⟯ := adj_inv f
  rw [e] at h
  rw [h, Finsupp.support_neg]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Finsupp.neg_apply, neg_neg]

end H
end DivisorOfZerosDegree

namespace DivisorOfZerosDegree
section P
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem unif_pos {V : HPlace k L} {s : L} (hs : IsUnif V s) : 0 < V.1.valuation s := by
  rcases eq_or_ne (V.1.valuation s) 0 with h0 | h0
  · exfalso
    obtain ⟨x, hx⟩ : ∃ x : L, x ∉ V.1 := by
      by_contra hc; push Not at hc
      exact V.2.2 (eq_top_iff.2 fun x _ => hc x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
    have h1 : V.1.valuation x⁻¹ < 1 := by
      have : 1 < V.1.valuation x := by
        by_contra hle; push Not at hle; exact hx ((V.1.valuation_le_one_iff _).1 hle)
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ this
    have h2 := hs.2 _ h1
    rw [h0, le_zero_iff, Valuation.zero_iff] at h2
    exact inv_ne_zero hx0 h2
  · exact zero_lt_iff.2 h0

theorem val_zero_iff_valuation_lt_one {V : HPlace k L} {f : L} : Val V f 0 ↔ V.1.valuation f < 1 := by
  show V.1.valuation (f - algebraMap k L 0) < 1 ↔ _
  rw [map_zero, sub_zero]

theorem lt_iff {V : HPlace k L} {f s : L} {D : HDiv k L} (hD : IsDivOf k L f D) (hs : IsUnif V s) :
    V.1.valuation f < 1 ↔ 0 < D V := by
  rw [hD V s hs]; exact zpow_lt_one_iff_right_of_lt_one₀ (unif_pos hs) hs.1

theorem le_iff {V : HPlace k L} {f s : L} {D : HDiv k L} (hD : IsDivOf k L f D) (hs : IsUnif V s) :
    V.1.valuation f ≤ 1 ↔ 0 ≤ D V := by
  rw [hD V s hs]; exact zpow_le_one_iff_right_of_lt_one₀ (unif_pos hs) hs.1

theorem max_eq (x : ℤ) : max x 0 = if 0 < x then x else 0 := by
  split_ifs with h <;> omega

end P
end DivisorOfZerosDegree
end PadicSections.G.LocalCurveModels
