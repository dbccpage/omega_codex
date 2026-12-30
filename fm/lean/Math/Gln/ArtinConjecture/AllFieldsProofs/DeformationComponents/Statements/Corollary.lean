import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def ST.cor : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (w₁ : ℕ)
    (hw₁ : 2 * (p ^ 2 - 1) ∣ w₁) (V V' : PadicHodge.LRep p C.N)
    (hX : ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, ∀ (_ : FiniteDimensional ℚ_[p] E),
      ∃ (X : Dom E) (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w₁) X ρX ∧ ContainsCompanionCrystallineReps C 𝒦 w₁ ρX ∧
        (∃ x : X.Pt, pt ρX x = fun s => (V' s.1).val) ∧
        ∀ W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p), IsLiftQ W →
          Conj W (fun s : 𝒦.fixingSubgroup => (V s.1).val) → ∃ x : X.Pt, pt ρX x = W)
    (h3 : OrdinaryTupleProperty C 𝒦 w₁ V'),
    Reaches C 𝒦 w₁ fun s => (V s).val

end ArtinAllFieldsProofs.CrystallinePath
