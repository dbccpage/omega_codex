import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.LaplaceExpansion
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Rows
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.CoefficientMap
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DivisorIndependence
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem curveDivisor_deg_add (A A' : C.Dv) : (A + A').deg = A.deg + A'.deg :=
  (B.degHom Ω C.F).map_add A A'

theorem curveDivisor_deg_sub (A A' : C.Dv) : (A - A').deg = A.deg - A'.deg :=
  (B.degHom Ω C.F).map_sub A A'

theorem exists_level_ge_three_divisors (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (D D' Z : C.Dv) :
    ∃ E : C.Dv, D ≤ 2 • E ∧ D' ≤ 2 • E ∧ Z ≤ 2 • E ∧ (C.g : ℤ) ≤ E.deg := by
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  let A : C.Dv := D.mapRange abs abs_zero + D'.mapRange abs abs_zero + Z.mapRange abs abs_zero
  let E : C.Dv := A + C.g • (Finsupp.single C.inf 1 : C.Dv)
  have hA : 0 ≤ A := by
    intro V
    simp only [A, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
    positivity
  have hE : ∀ V, A V ≤ E V := by
    intro V
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hle : ∀ (X : C.Dv) (V : C.CurvePlace₂), X V ≤ 2 * E V → X V ≤ (2 • E) V := by
    intro X V h
    simpa [Finsupp.smul_apply] using h
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro V; apply hle; have := hE V
    simp only [A, Finsupp.add_apply, Finsupp.mapRange_apply] at this
    linarith [le_abs_self (D V), abs_nonneg (D' V), abs_nonneg (Z V), abs_nonneg (D V)]
  · intro V; apply hle; have := hE V
    simp only [A, Finsupp.add_apply, Finsupp.mapRange_apply] at this
    linarith [le_abs_self (D' V), abs_nonneg (D' V), abs_nonneg (Z V), abs_nonneg (D V)]
  · intro V; apply hle; have := hE V
    simp only [A, Finsupp.add_apply, Finsupp.mapRange_apply] at this
    linarith [le_abs_self (Z V), abs_nonneg (D' V), abs_nonneg (Z V), abs_nonneg (D V)]
  · have h1 := deg_nonneg_of_nonneg_of_place_deg_one hd hA
    have h2 : B.HDiv.deg (C.g • (Finsupp.single C.inf 1 : C.Dv)) = C.g := by
      change (B.degHom Ω C.F) _ = _
      rw [map_nsmul]
      change C.g • B.HDiv.deg (Finsupp.single C.inf 1 : C.Dv) = _
      rw [deg_single_one_of_place_deg_one₂ hd]
      simp
    change (C.g : ℤ) ≤ (A + _).deg
    rw [curveDivisor_deg_add, h2]
    linarith

end Cv

end PadicSections.G.ThetaVarieties
