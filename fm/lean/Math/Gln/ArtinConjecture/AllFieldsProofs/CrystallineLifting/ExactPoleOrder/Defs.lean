import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BaseRepresentation.DeRhamTypes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.ExactPoleOrder
variable {p : ℕ} [Fact p.Prime]

def partialCharacterProduct (C : Const p) (χ : PadicHodge.Γ p → (Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ) (w i : ℕ) (g : PadicHodge.Γ p) : (Qp p)ˣ :=
  ∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w (Equiv.swap 0 (Fin.last _) l) g else 1

structure WedgeTwistInvariantVector₂ (C : Const p) (𝒦 : PField p) (V : LRep p C.N) (χ : PadicHodge.Γ p → (Qp p)ˣ)
    (u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ) (w i : ℕ) (v : PeriodModule.Sub C.N i → ArtinSoluble.P.BdRScalarExtension p) : Prop where
  ee : ∀ s, v s ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p
  inv : ∀ g ∈ (𝒦.fixingSubgroup : Subgroup (PadicHodge.Γ p)), (PeriodModule.twistedExteriorPower₂ i (fun h => (V h).val) (partialCharacterProduct C χ u w i) g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ
    (fun s => ArtinSoluble.P.DeRhamPeriods₂.ga g (v s)) = v

end ArtinAllFieldsProofs.ExactPoleOrder
