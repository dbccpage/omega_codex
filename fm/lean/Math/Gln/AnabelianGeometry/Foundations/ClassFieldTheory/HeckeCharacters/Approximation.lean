import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.WellDefined

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_isMulIdeleOneMod (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (M : Finset (B.HPlace ka K)) (x : Ide ka K) : ∃ a : K, a ≠ 0 ∧ isMulIdeleOneMod M x a := by
  obtain ⟨Dx, hDx⟩ := hB.2.2.2.2.2.2.2.2 x
  set n : ℤ := 1 + ∑ V ∈ M, |Dx V| with hn
  obtain ⟨c, hc⟩ := hB.2.2.2.2.2.2.2.1 M (fun V => (((x : B.HPlace ka K → Kˣ) V)⁻¹ : Kˣ))
    (fun V => (pi V : K)) n (fun V _ => hpi V)
  have claim : ∀ V ∈ M, V.1.valuation (c * ((x : B.HPlace ka K → Kˣ) V : K) - 1) < 1 := by
    intro V hV
    have hxv : ((x : B.HPlace ka K → Kˣ) V : K) ≠ 0 := Units.ne_zero _
    have e : c * ((x : B.HPlace ka K → Kˣ) V : K) - 1 =
        (c - ((((x : B.HPlace ka K → Kˣ) V)⁻¹ : Kˣ) : K)) * ((x : B.HPlace ka K → Kˣ) V : K) := by
      rw [sub_mul, Units.inv_mul]
    rw [e, map_mul, hDx V _ (hpi V)]
    have h0 : 0 < V.1.valuation (pi V : K) := zero_lt_iff.2 (B.Voc_unif_ne_zero V (hpi V))
    have h1 := (hpi V).1
    have hle : (1 : ℤ) ≤ n + Dx V := by
      have := Finset.single_le_sum (f := fun V => |Dx V|) (fun i _ => abs_nonneg _) hV
      have := neg_abs_le (Dx V)
      beta_reduce at *
      rw [hn]; linarith
    calc V.1.valuation (c - ((((x : B.HPlace ka K → Kˣ) V)⁻¹ : Kˣ) : K)) *
          V.1.valuation (pi V : K) ^ Dx V
        ≤ V.1.valuation (pi V : K) ^ n * V.1.valuation (pi V : K) ^ Dx V := by
          gcongr
          exact hc V hV
      _ = V.1.valuation (pi V : K) ^ (n + Dx V) := (zpow_add₀ h0.ne' _ _).symm
      _ ≤ V.1.valuation (pi V : K) ^ (1 : ℤ) := (zpow_right_strictAnti₀ h0 h1).antitone hle
      _ < 1 := by rw [zpow_one]; exact h1
  by_cases hc0 : c = 0
  · refine ⟨1, one_ne_zero, fun v hv => absurd (claim v hv) ?_⟩
    simp [hc0]
  · exact ⟨c, hc0, claim⟩
end FunctionFieldLFunctionRoots
end G
end PadicSections
