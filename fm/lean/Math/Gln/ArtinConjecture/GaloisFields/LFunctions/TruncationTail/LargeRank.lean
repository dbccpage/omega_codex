import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem w0_A3 (h3 : ArtinGalois.PW.CompactGroupMomentBounds) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hk : BaseField k) (c : Consts) :
    ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ), Tw.N = 2 * n + 1 → N₀ ≤ Tw.N → (W0 T Tw n gc).A3 c := by
  obtain ⟨N₀, hN⟩ := h3 k k' L K hS T c
  refine ⟨N₀, fun Tw n hN1 hN2 => ?_⟩
  obtain ⟨hp, hi, hsup, hl31, hl32⟩ := hN Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hk hN1 hN2
  exact
  { prob := hp
    inv := hi
    probΩ := fun i => by
      show IsProbabilityMeasure (Measure.dirac ())
      infer_instance
    mono := fun i => fun _ _ _ => le_rfl
    one := fun i => by show _ ∈ (⊤ : Submodule ℂ (Unit → ℂ)); exact Submodule.mem_top
    mul := fun i _ _ _ _ _ _ _ _ => by show _ ∈ (⊤ : Submodule ℂ (Unit → ℂ)); exact Submodule.mem_top
    cj := fun i _ _ _ => by show _ ∈ (⊤ : Submodule ℂ (Unit → ℂ)); exact Submodule.mem_top
    meas := fun i l b _ => ⟨measurable_from_top, ⟨‖b ()‖, fun o => le_of_eq (by rfl)⟩⟩
    dim := ⟨1, fun i l hl => ⟨by
        show Module.Finite ℂ (⊤ : Submodule ℂ (Unit → ℂ))
        infer_instance, by
        show ((Module.finrank ℂ (⊤ : Submodule ℂ (Unit → ℂ)) : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + Real.log l) ^ 1
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
        have := Real.log_nonneg hl
        push_cast; linarith⟩⟩
    sup := hsup
    l31 := hl31
    l32 := hl32 }

end ArtinGaloisProofs.MeanTailBound
