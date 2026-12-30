import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.SolubleTowerFamilies
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProjectionFormula
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CompositumGaloisClosure

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.FieldFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.WeakTransferTowers

def St_base : Prop := (LiftsAndProducts → FieldClass.LiftsAndProducts) ∧ IsSolubleClosedTransferClass FieldClass.Reach ∧ (∀ (F : Type) [Field F] [NumberField F], FieldClass.Reach F → ProdCof F) ∧ (LastEv → LastWide → FieldClass.ReachOfTransfers) ∧
  ∀ (k : Type) [Field k] [NumberField k] (ι : Type) [Finite ι] (g : ι → Form k) (B : Finset (Pl k)), (∀ i, Eigen (g i)) → ∃ S : Finset (Pl k), FieldClass.LevelPlaces S ∧ B ⊆ S ∧ ∀ i, ∃ a, Par (g i) S a
def St_two : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (B : Finset (Pl k)) (B' : Finset (Pl K)), ∃ N S S', OvN N S ∧ OvN N S' ∧ B ⊆ S ∧ B' ⊆ S' ∧ Over S S'
def LiftsInductionsDegreeOne : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], Module.finrank k K = 1 → StF k K
def LiftsInductionsSolubleGalois : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], FieldClass.Reach k → Group.IsSolvable Gal(K/k) → FieldClass.Reach K ∧ StF k K
def St_abv : Prop := ∀ C, Fam C → ∀ (K : Type) [Field K] [NumberField K], Abv C K → C ℚ ∧ FieldClass.Reach K ∧ StF ℚ K
def St_QAll : Prop := SolubleTowerConsequences

end GeneralLinearForms.FieldFamilies
