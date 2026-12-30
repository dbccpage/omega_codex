import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.AutomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.AlmostPerfect
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂

theorem almostTraceOfTraceLemmaAndIsometry_thm : almostTraceOfTraceLemmaAndIsometry := by
  intro p _ CC _ _ _ _ _ S hAP hP hI ε r κ hK
  exact use_of_trace_lemma S hAP κ r (hP ε r κ hK) (hI ε r κ hK) (constantFieldProperties_thm p CC S)
    (kummerKernelEqRootStabilizer_thm p CC S ε r κ hK) (rootFieldAutExtends_thm p CC S ε r κ hK)

theorem almostTraceOfTraceLemma_of_Isom (hI : rootFieldAutIsometric) : almostTraceOfTraceLemma := by
  intro hAP p _ CC _ _ _ _ _ S ε r κ hK
  exact almostTraceOfTraceLemmaAndIsometry_thm p CC S hAP (fun ε r κ hK => rootFieldPthPowerProperty_holds p CC S ε r κ hK)
    (fun ε r κ hK => hI p CC S ε r κ hK) ε r κ hK

theorem Use_of_Isom (hI : rootFieldAutIsometric) :
    ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
      [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
      ∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ :=
  almostTraceOfTraceLemma_of_Isom hI almostPurity_holds

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
