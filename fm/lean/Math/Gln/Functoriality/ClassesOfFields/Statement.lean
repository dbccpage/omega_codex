import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Statement
import Gln.Functoriality.AdmissibleClasses.Statements.FieldClass
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.RepresentationStatement
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLift
set_option autoImplicit false
open NumberField
namespace ArtinSoluble.H

structure Over (F : Type) [Field F] [NumberField F] : Prop where
  ramanujan : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → AutomorphicRepresentation.Ramanujan F r
  tempered : ∀ f : RamanujanSelberg.Form F, f.n ≤ 6 ∨ (f.n = 7 ∧ CyclicBaseChange.EssSelfDual f) ∨ (f.n ≤ 12 ∧ CyclicBaseChange.Dihedral f) → f.Tempered
  tensor : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → AutomorphicRepresentation.Tensor F r (AutomorphicRepresentation.Automorphic r ArtinGalois.Head.M) ∧ AutomorphicRepresentation.TensorAll F r
  sym : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → AutomorphicRepresentation.SymPower F r (AutomorphicRepresentation.Automorphic r ArtinGalois.Head.M) ∧ TransferCuspidality.R.SymCrit F r
  satoTate : CompletedLFunctionResults.TrichotomySatoTateRankTwo F

def FunctorialityForClass (Ad : ∀ (F : Type) [Field F], Prop) : Prop :=
  LocalCorrespondence.LLC ∧ (∀ (F : Type) [Field F] [NumberField F], Ad F → Over F) ∧ AutomorphicRepresentation.Par.FunctorialityAndRigidityOverClass Ad

def FunctorialityForLayers : Prop := FunctorialityForClass Main.Wide.IsLayer

end ArtinSoluble.H
