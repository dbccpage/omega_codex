import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DigitUniformTuple
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Interpolation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone Finset DigitHeight DigitHeight.DigitWeight ModP DigitProfile
  SpectralMeasure FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FractionHeight

variable {n : ℕ} {κ : Type} {P : PolynomialCoords κ} {A : κ → DigitWeight n}

theorem isInterlaced_low {o : κ → ℕ} (le : ∀ i, o (P.upper i) ≤ o (P.lower i))
    (le_succ : ∀ i, o (P.lower i) ≤ o (P.upper i) + 1) : P.IsInterlaced (low n <| o ·) := by
  refine ⟨fun i => interlaced_low (le i) (le_succ i), fun i l μ pos => ?_⟩
  obtain zero | ne := eq_or_ne ((low n (o (P.lower i))).1 l μ) 0
  · rw [zero, NNReal.coe_zero]
    positivity
  · simp [low_apply_eq l μ ne]

theorem isSaturatedBy_smul_low [Fintype κ] {o : κ → ℕ} (le : ∀ x, P.order x ≤ o x)
    (rises : ∀ i, o (P.lower i) + 1 ≤ o (P.upper i)) :
    P.IsSaturatedBy (A ·) fun x => (o x : ℝ≥0) • low n n := by
  have covers (x l μ) (ne : (A x).1 l μ ≠ 0) : μ ≤ (low n n).1 l μ := by
    obtain ⟨lt, mem⟩ := isSupportedIn (A x) ne
    simp [coe_low, lt, band_eq_indicator_Ioc, mem, -Set.mem_Ioc]
  have compact := (isCompactlySupported <| A ·)
  let D (x) := (((o x - P.order x : ℕ) : ℝ≥0) • low n n).1
  have D_rises (i) : D (P.lower i) ≤ D (P.upper i) :=
    smul_mono (mod_cast by grind [P.order_upper]) le_rfl
  have flag : P.IsSaturatedBy (A ·) (P.flagProfile (fun _ => low n n) ∘ P.rev) :=
    P.isSaturatedBy_flagProfile compact (fun _ => rfl) (fun _ => rfl) covers
  convert flag.add compact D_rises with x
  simp [D, PolynomialCoords.flagProfile, ← add_smul, le]

end FractionHeight
