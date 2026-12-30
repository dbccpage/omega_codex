import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

theorem uniq_holds : BelongingPolynomialUnique := by
  intro p _ k K _ _ _ om S Q b L₁ L₂ h₁ h₂
  have hc : ∀ n, L₁.coeff n = L₂.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [h₁.2.1, h₂.2.1]
      · have e₁ := h₁.2.2 n hn
        have e₂ := h₂.2.2 n hn
        have hs : ∑ m ∈ Finset.Icc 1 n, sm (K := K) k om S Q m b * L₁.coeff (n - m) =
            ∑ m ∈ Finset.Icc 1 n, sm (K := K) k om S Q m b * L₂.coeff (n - m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [ih (n - m) (by omega)]
        have hn0 : (n : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_left_cancel₀ hn0 (by rw [e₁, e₂, hs])
  exact Polynomial.ext hc

theorem int_of (hg : PadicSections.G.CharacterLPolynomial.RamifiedSUnitLPolynomialBound) (he : PadicSections.G.CharacterLPolynomial.FunctionFieldHasGenus) (hl : PadicSections.G.CharacterLPolynomial.ProjectiveLineFourPlaces)
    (hu : PadicSections.G.SUnitExceptionalSet.SourceMonomialIsSUnit) : AuxiliaryPrimeStatement₃ := by
  intro p _ F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K'' X hX hk om n hn a ha LV LU hBV hBU
  have hX' := hX
  obtain ⟨hfin, hch, hfun, hc0, hc1, hSf, hSn, hSP, -⟩ := hX'
  haveI := hfin
  haveI := hch
  have haE : a ∉ SUnitExceptionalSet.ExSet X n := ha
  have ha0 : a ≠ 0 := fun h => haE (Or.inl h)
  have hram : ∃ v ∈ X.S, ¬ ∃ y : K'', v.valuation (ba X n a) = v.valuation y ^ (qq X ^ n - 1) := by
    by_contra hc'
    push_neg at hc'
    exact haE (Or.inr hc')
  obtain ⟨g, hg'⟩ := he X.k K'' hfun
  obtain ⟨hb0, hbS⟩ := hu p K'' X hX n a
  obtain ⟨LU', -, hBU', hCU⟩ := hg p X.k K'' hfun g hg' X.S hSf hSn hSP om n hn (ba X n a) hb0 hbS hram
  obtain ⟨hKV, hg0, hVf, hVn, hVP, -, hVu⟩ := hl p X.k X.c hc0 hc1
  obtain ⟨h0, hS, hr⟩ := hVu n hn a
  obtain ⟨LV', -, hBV', hCV⟩ := hg p X.k (RatFunc X.k) hKV 0 hg0 (FourPuncturePlaces X.k X.c) hVf hVn hVP om n hn _
    h0 hS (hr ha0)
  rw [uniq_holds p X.k (RatFunc X.k) om _ _ _ LV LV' hBV hBV',
    uniq_holds p X.k K'' om _ _ _ LU LU' hBU hBU']
  exact ⟨hCV, hCU⟩

end LFunctionModPrime
end G
end PadicSections
