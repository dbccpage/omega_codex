import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
section
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LocT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem half_sup (X : Finset (Pl E)) (hX : ∀ w ∈ X, cP w ≠ w ∧ cP w ∉ X) : ∃ W : UnitaryTraceComparison.Half E, (X : Set (Pl E)) ⊆ W.W := by
  simp only [UnitaryLift.cP] at hX ⊢
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Pl E)
  refine ⟨⟨{w | AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ (w ∈ X ∨ (AutomorphyLiftingStatement.conjPlace E w ∉ X ∧ f w < f (AutomorphyLiftingStatement.conjPlace E w)))}, fun w => ?_, fun w h h' => ?_⟩, fun w hw => ?_⟩
  · have cc : AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E w) = w := AutomorphyLiftingStatement.cPl_cPl w
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hw
      by_cases a : w ∈ X
      · exact .inl ⟨hw, .inl a⟩
      by_cases b : cP w ∈ X
      · exact .inr ⟨by rw [cc]; exact Ne.symm hw, .inl b⟩
      rcases lt_or_gt_of_ne (hf.ne (Ne.symm hw)) with e | e
      · exact .inl ⟨hw, .inr ⟨b, e⟩⟩
      · exact .inr ⟨by rw [cc]; exact Ne.symm hw, .inr ⟨by rwa [cc], by rwa [cc]⟩⟩
    · rintro (h | h)
      · exact h.1
      · exact fun e => h.1 (by rw [cc]; exact e.symm)
  · have cc : AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E w) = w := AutomorphyLiftingStatement.cPl_cPl w
    simp only [Set.mem_ofPred_eq, cc] at h h'
    rcases h with ⟨_, a | ⟨a1, a2⟩⟩ <;> rcases h' with ⟨_, b | ⟨b1, b2⟩⟩
    · exact (hX w a).2 b
    · exact b1 a
    · exact a1 b
    · omega
  · exact ⟨(hX w hw).1, .inl hw⟩
theorem W_inf (W : UnitaryTraceComparison.Half E) : W.W.Infinite := fun h => UnitaryTraceComparison.Gl.split_inf E ((h.union (h.image (AutomorphyLiftingStatement.conjPlace E))).subset
  fun w hw => ((W.spec w).1 hw).imp id fun h => ⟨_, h, AutomorphyLiftingStatement.cPl_cPl w⟩)
end LocT
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
  (a : EmbeddingWeights E n) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y)
structure AgreesAwayFromConjugatePair (u : Pl E) (Pi : Cusp E (Fin (2 * n + 1))) : Prop where
  coh : Coh a Pi
  split : ∀ w (hw : w ∉ Z.SB), cP w ≠ w → w ≠ u → w ≠ cP u → IsSplitLocalComponent₂ M N w (Z.pull hw (Pi.loc w))
  div : ∀ w ∈ Z.SB, ∀ ρ σ, IsSplitLocalComponent₂ M N w ρ → IsJacquetLanglandsSupercuspidal (n := n) ρ σ → Pi.IsLoc w σ
  unr : ∀ v (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∃ z,
    AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)) σ ∧ ∀ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms (uEig z) → AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α
def InertExponentCondition (Pi : Cusp E (Fin (2 * n + 1))) : Prop :=
  ∀ v (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → ∀ θ, UnitaryLift.HasJacquetExponentsBoundedBy (Pi.loc (chosenPlaceAbove₂ v).1) θ → ∀ i lam, 1 ≤ i → i ≤ n →
    UnitaryLift.IsJacquetModuleEigenvalue σ (UnitaryLift.contractedUnipotentRadical (UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) (UnitaryLift.mG (UnitaryLift.tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i))) lam →
    ‖lam‖ ≤ UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) * SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 ^ (i * θ)
variable {Z a M N}
theorem unitaryRelated_of_agreesAway {u u' : Pl E} {Pi : Cusp E (Fin (2 * n + 1))} (h : AgreesAwayFromConjugatePair Z a M N u Pi) (h' : AgreesAwayFromConjugatePair Z a M N u' Pi)
    (e1 : u' ≠ u) (e2 : u' ≠ cP u) (hx : InertExponentCondition Z M N Pi) : IsBaseChangeOfConstituent Z a M N Pi where
  coh := h.coh
  split w hw hc := by
    by_cases e : w = u ∨ w = cP u
    · refine h'.split w hw hc ?_ ?_
      · rcases e with rfl | rfl
        · exact Ne.symm e1
        · exact Ne.symm e2
      · rcases e with rfl | rfl
        · intro x; exact e2 (by rw [x, LocB.conjPlace_conjPlace_eq_self])
        · intro x; exact e1 (by rw [← LocB.conjPlace_conjPlace_eq_self u', ← x, LocB.conjPlace_conjPlace_eq_self])
    · push Not at e
      exact h.split w hw hc e.1 e.2
  div := h.div
  unr := h.unr
  exp := hx
end Up
end UnitaryBaseChange
end
end
