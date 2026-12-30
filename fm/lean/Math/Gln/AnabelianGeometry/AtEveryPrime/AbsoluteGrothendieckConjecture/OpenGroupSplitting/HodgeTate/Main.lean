import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.DataByWeights

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_hodgeTateData_of_full_pair_atEveryPrime (hE : StableSubspaceWeightBasis p) (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) (H0 : Subgroup (padicInertiaSubgroup p))
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p])
    (hP : Pair p ρ V act ab) (hF : Full p ρ V ab)
    (hsp : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isCyclotomicEigenHom p ρ V act.G 0 ψ ∨ isCyclotomicEigenHom p ρ V act.G 1 ψ})
    (hnz : ∃ φ ∈ HomsOfWeight₂ p ρ V 1, φ ≠ 0) :
    ∃ (d e : ℕ) (hh : h = d + 1 + e) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), openActionHodgeTateData p d e (hh ▸ act) c up := by
  obtain ⟨k, C, ⟨i0, hi0⟩, h1, h2, h3, h4, h5, h6, h7⟩ := hodgeTate_data_indexed_by_weights_atEveryPrime hE hT hp ρ hA hV hP hF hsp hnz
  have hpos : 0 < Fintype.card {i // k i = 1} := Fintype.card_pos_iff.mpr ⟨⟨i0, hi0⟩⟩
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card {i // k i = 1} = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨e, he⟩ : ∃ e, Fintype.card {i // ¬k i = 1} = e := ⟨_, rfl⟩
  have hle := Fintype.card_subtype_le (fun i : Fin h => k i = 1)
  have hc := Fintype.card_subtype_compl (fun i : Fin h => k i = 1)
  simp only [Fintype.card_fin] at hle hc
  have hh : h = d + 1 + e := by omega
  subst hh
  exact ⟨d, e, rfl, _, _, ht_reindex k C (Fintype.equivFinOfCardEq hd).symm
    (Fintype.equivFinOfCardEq he).symm h1 h2 h3 h4 h5 h6 h7⟩

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
