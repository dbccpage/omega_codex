import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.JetsAndSpans
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem Klein.exists_thetaSystem_spans [NumberField K] {Rel} (Θ : Klein K n g ι Rel) (hn : n ≠ 0)
    (sp : Spans Θ.o (normalisedThetaFunction Θ)) : ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K')
      (X : GalRep K' n) (T : ThetaSystem₂ X g ι), K ≤ K' ∧ Spans T.o T.Y ∧ T.Imm ∧
      ∀ (γ : ℂ ≃ₐ[K'] ℂ) (N : ℕ), N ≠ 0 →
        ∃ U, Rel γ.toRingEquiv N U ∧ U.map (Int.cast : ℤ → ZMod N) = X.r N γ :=
  exists_thetaSystem_spans_of_klein_spans Θ hn sp

end MumfordTateTateForms
