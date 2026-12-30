import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.SumOfTracesLemmas

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem traceToAdjoinSimple_mem_place (hTi : TraceIntegralAtPlace) (hTv : TraceValueAtRationalPlace) (hU : RationalPlaceUniformizer) [Finite ka] (hK : B.IsFunField ka K)
    (φ : K) (e : B.HDiv ka K) (he : 0 ≤ e) (hφ : ∀ v, Og v φ (-e v)) (a : K) (hta : Transcendental ka a)
    (hae : ∀ v ∈ e.support, Og v (a - 1) (e v + 1)) (x : B.HPlace ka K) :
    traceToAdjoinSimple (ka := ka) a φ ∈ x.1 := by
  obtain ⟨hu, -, -, -, hdv, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hE1 : ∀ v ∈ e.support, v.1.valuation (a - 1) < 1 := fun v hv => by
    obtain ⟨t, ht⟩ := hu v
    have := he v
    exact lt_of_le_of_lt (hae v hv t ht) (zpow_lt ht.1 (by simp at this; omega))
  have hφint : ∀ y : B.HPlace ka K, e y = 0 → φ ∈ y.1 := fun y hy => by
    obtain ⟨t, ht⟩ := hu y
    have := (hφ y) t ht
    rw [hy, neg_zero, zpow_zero] at this
    exact (y.1.valuation_le_one_iff _).1 this
  have ha1 : a - 1 ≠ 0 := fun h0 => hta (by
    have : a = algebraMap ka K 1 := by rw [map_one]; linear_combination h0
    rw [this]; exact isAlgebraic_algebraMap 1)
  have ha1E : a - 1 ∈ IntermediateField.adjoin ka ({a} : Set K) :=
    sub_mem (IntermediateField.mem_adjoin_simple_self ka a) (one_mem _)
  by_cases hx1 : x.1.valuation (a - 1) < 1
  · obtain ⟨D1, hD1⟩ := hdv (a - 1) ha1
    have hD1' : B.IsDivOf ka K (a - algebraMap ka K 1) D1 := by rw [map_one]; exact hD1
    have hzero : ∀ y : B.HPlace ka K, 0 < D1 y → y.1.valuation ((a - 1) * φ) < 1 := by
      intro y hy
      obtain ⟨t, ht⟩ := hu y
      have hya : y.1.valuation (a - 1) < 1 := by rw [hD1 y t ht]; exact zpow_lt ht.1 hy
      by_cases hey : e y = 0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((y.1.valuation_le_one_iff _).2 (hφint y hey))) hya
      · have hmem : y ∈ e.support := Finsupp.mem_support_iff.2 hey
        have h1 := hae y hmem t ht
        have h2 := (hφ y) t ht
        rw [map_mul]
        by_cases ht0 : y.1.valuation t = 0
        · rw [ht0] at h1
          have : y.1.valuation (a - 1) = 0 := le_antisymm (h1.trans (by
            rw [zero_zpow _ (by have := he y; simp at this; omega)])) zero_le
          rw [this, zero_mul]; exact zero_lt_one
        · calc _ ≤ y.1.valuation t ^ (e y + 1) * y.1.valuation t ^ (-e y) := mul_le_mul' h1 h2
            _ = y.1.valuation t := by rw [← zpow_add₀ ht0]; ring_nf; rw [zpow_one]
            _ < 1 := ht.1
    have hx0 : 0 < D1 x := by
      obtain ⟨t, ht⟩ := hu x
      have h := hD1 x t ht
      refine pos_of_zpow_lt_one_of_lt_one₂ ht.1 (h ▸ hx1) ?_
      rw [← h]; exact (Valuation.ne_zero_iff _).2 ha1
    obtain ⟨hh, hres⟩ := hTv ka K hK a hta 1 D1 hD1' ((a - 1) * φ)
      (fun y hy => (y.1.valuation_le_one_iff _).1 (le_of_lt (hzero y hy))) x hx0
    have hz : ∀ y ∈ D1.support.filter (fun y => 0 < D1 y), residueTraceAtPlace y ((a - 1) * φ) = 0 := by
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      have hm : (a - 1) * φ ∈ y.1 := (y.1.valuation_le_one_iff _).1 (le_of_lt (hzero y hy'))
      unfold residueTraceAtPlace
      rw [dif_pos hm]
      have : IsLocalRing.residue y.1 ⟨(a - 1) * φ, hm⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
        exact hzero y hy'
      rw [this, map_zero]
    rw [Finset.sum_eq_zero (fun y hy => by rw [hz y hy, mul_zero]), map_zero,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hres
    have hlt : x.1.valuation ((a - 1) * traceToAdjoinSimple (ka := ka) a φ) < 1 := by
      rw [← trA_mul a φ (a - 1) ha1E]; exact hres
    have := hU ka K hK a hta 1 x (by rw [map_one]; exact hx1) _
      (mul_mem ha1E (trA_mem a φ)) hlt
    rwa [map_one, mul_div_cancel_left₀ _ ha1] at this
  · apply hTi ka K hK a hta φ x
    intro x' hx'
    by_cases hex : e x' = 0
    · exact hφint x' hex
    · exfalso
      apply hx1
      have hlt := hE1 x' (Finsupp.mem_support_iff.2 hex)
      rw [valuation_lt_one_iff_inv_not_mem₁₀ _ ha1] at hlt ⊢
      intro hin
      exact hlt ((hx' _ (inv_mem ha1E)).1 hin)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
