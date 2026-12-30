import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Multiplicative
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isUnif_chosenUniformizer {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) : B.IsUnif V (un C V) := by
  have h : ∃ τ : C.F, B.IsUnif V τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  unfold un; rw [dif_pos h]; exact Classical.choose_spec h

theorem leadingCoeff_ne_zero_of_valuation_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t)
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0))
    {f : C.F} {m : ℤ} (hv : V.1.valuation f = V.1.valuation t ^ (-m)) : C.cf V t m f ≠ 0 := by
  intro h0
  have hall : ∀ j, m - 1 < j → C.cf V t j f = 0 := by
    intro j hj
    rcases eq_or_lt_of_le (show m ≤ j by omega) with rfl | hlt
    · exact h0
    · exact (hN f m).1 (le_of_eq hv) j hlt
  have hle := (hN f (m - 1)).2 hall
  have hv0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  rw [hv, show -(m - 1) = -m + 1 by ring, zpow_add₀ hv0, zpow_one] at hle
  have hpos : (0 : _) < V.1.valuation t ^ (-m) := zero_lt_iff.2 (zpow_ne_zero _ hv0)
  have h1 : 1 ≤ V.1.valuation t := by
    have := (le_mul_iff_one_le_right hpos).1 hle
    exact this
  exact absurd ht.1 (not_lt.2 h1)

end PadicSections.G.Mv
