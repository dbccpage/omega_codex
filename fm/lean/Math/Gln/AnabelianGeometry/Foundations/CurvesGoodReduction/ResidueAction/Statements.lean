import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.SectionsActionCocycle
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.GroupForm

noncomputable section

namespace PadicSections
namespace V

open B

def TowRes_IsOf {L : Type} [Field L] {q : ℕ} [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) (O : ValuationSubring L) : Prop :=
  ∀ a : L, a ∈ O ↔ ‖j (algebraMap L (AlgebraicClosure L) a)‖ ≤ 1

def TowRes_Good (L FL : Type) [Field L] [Field FL] [Algebra L FL] {q : ℕ} [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) : Prop :=
  ∃ O : ValuationSubring L, TowRes_IsOf j O ∧
    ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
      (G : GoodRed L O FL Fb), G.NoDefect

def GoodReductionAtAlmostAllPrimes : Prop :=
  ∀ (L FL : Type) [Field L] [NumberField L] [Field FL] [Algebra L FL], IsFunField L FL →
    ∃ T : Finset ℕ, ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q),
      q ∉ T → TowRes_Good L FL j

def TowerInertiaActsTrivially : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
      TowRes_Good L FL j →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → TowResG_Unr α c j

def TowerResidueContact : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
      TowRes_Good L FL j →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → TowResG_Con α c pt j

theorem towerResidueActionAlmostAll_of_three (hA : GoodReductionAtAlmostAllPrimes) (hU : TowerInertiaActsTrivially) (hC : TowerResidueContact) :
    TowerResidueActionAlmostAll := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp hp2
  obtain ⟨T, hT⟩ := hA L FL hH.funField
  refine ⟨insert p T, Finset.mem_insert_self _ _, fun S hS V₀ W₀ s₀ pt W s α c h => ?_⟩
  apply TowResG_res
  intro q hq j hqS
  have hqp : q ≠ p := by
    rintro rfl
    exact hqS (hS (Finset.mem_insert_self _ _))
  have hqT : q ∉ T := fun h' => hqS (hS (Finset.mem_insert_of_mem h'))
  have hG := hT q hq j hqT
  exact ⟨hU L FL F E hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c h,
    hC L FL F E hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c h⟩

end V
end PadicSections
