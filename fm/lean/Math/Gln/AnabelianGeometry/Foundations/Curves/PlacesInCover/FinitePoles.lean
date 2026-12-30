import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.FunctionFieldMapFinite
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.PoleNumbers
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

noncomputable section
open Classical

namespace PadicSections.G.PlaceComapCount
open PadicSections.B

theorem lt_one_comap {K L : Type} [Field K] [Field L] (R : ValuationSubring L) (φ : K →+* L) (x : K)
    (h : (R.comap φ).valuation x < 1) : R.valuation (φ x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hge
  rw [not_lt] at hge
  have h2 : (φ x)⁻¹ ∈ R := (R.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge)
  have h3 : x⁻¹ ∈ R.comap φ := by rw [ValuationSubring.mem_comap, map_inv₀]; exact h2
  have h4 := ((R.comap φ).valuation_le_one_iff _).2 h3
  rw [map_inv₀] at h4
  have h5 : (R.comap φ).valuation x ≠ 0 := by simpa using hx
  exact absurd h (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h5)).1 h4))

theorem fin_ne {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hL : IsFunField k L)
    {f : L} (hf : f ≠ 0) : {R : HPlace k L | R.1.valuation f ≠ 1}.Finite := by
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨D, hD⟩ := hdiv f hf
  refine D.support.finite_toSet.subset fun R hR => ?_
  by_contra h
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
  obtain ⟨t, ht⟩ := hunif R
  exact hR (by rw [hD R t ht, h, zpow_zero])

theorem fin_pole {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hL : IsFunField k L)
    (f : L) : {R : HPlace k L | f ∉ R.1}.Finite := by
  by_cases hf : f = 0
  · subst hf; simp
  exact (fin_ne hL hf).subset fun R hR h => hR ((R.1.valuation_le_one_iff f).1 (le_of_eq h))

end PadicSections.G.PlaceComapCount
