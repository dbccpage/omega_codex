import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.OrthonormalBasis
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def adj (F : PadicCoeffField p) (ζ : Qp p) : PadicCoeffField p := (IntermediateField.adjoin F {ζ}).restrictScalars ℚ_[p]

theorem mem_adj {F : PadicCoeffField p} {ζ y : Qp p} : y ∈ adj F ζ ↔ y ∈ IntermediateField.adjoin F {ζ} :=
  IntermediateField.mem_restrictScalars _

theorem le_adj (F : PadicCoeffField p) (ζ : Qp p) : F ≤ adj F ζ := fun x hx =>
  mem_adj.2 (IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : F))

theorem self_mem_adj (F : PadicCoeffField p) (ζ : Qp p) : ζ ∈ adj F ζ :=
  mem_adj.2 (IntermediateField.mem_adjoin_simple_self _ _)

end ArtinAllFieldsProofs.RootOfUnityAdjunction
