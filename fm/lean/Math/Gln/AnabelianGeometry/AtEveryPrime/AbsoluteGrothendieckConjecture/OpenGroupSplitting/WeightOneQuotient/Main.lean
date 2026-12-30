import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Spanning
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.Main

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def hodgeTateDataOfFullPairAtEveryPrime : Prop := ∀ (_ : StableSubspaceWeightBasis p) (_ : TateTwistNoInvariantsAtEveryPrime p) (_ : 2 ≤ p) (H0 : Subgroup (padicInertiaSubgroup p))
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (_ : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F)
    (_ : IsOpen (V : Set F)) (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p])
    (_ : Pair p ρ V act ab) (_ : Full p ρ V ab)
    (_ : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isCyclotomicEigenHom p ρ V act.G 0 ψ ∨ isCyclotomicEigenHom p ρ V act.G 1 ψ})
    (_ : ∃ φ ∈ HomsOfWeight₂ p ρ V 1, φ ≠ 0),
    ∃ (d e : ℕ) (hh : h = d + 1 + e) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), openActionHodgeTateData p d e (hh ▸ act) c up

theorem cl_main_of_atEveryPrime (hht : hodgeTateDataOfFullPairAtEveryPrime p) : CleanQuotientHodgeTateDataAtEveryPrime p := by
  intro hE hT H0 F _ _ _ _ _ _ ρ hGal hW V W hV hVW R b hb hnz
  obtain ⟨h, act, ab, hP, hKW, hFull, hsp⟩ := cl_pair_atEveryPrime p ρ hT hGal hW V W hV hVW R b hb
  obtain ⟨d, e, hh, c, up, hHT⟩ :=
    hht hE hT hGal.1 H0 F ρ hGal.2.2.2.2.1 V hV h act ab hP hFull hsp hnz
  subst hh
  exact ⟨d, e, act, ab, c, up, hP, hKW, hFull, hHT⟩

theorem cl_main_atEveryPrime : CleanQuotientHodgeTateDataAtEveryPrime p := cl_main_of_atEveryPrime p (@AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.exists_hodgeTateData_of_full_pair_atEveryPrime p _)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
