import Gln.Functoriality.Statements.Statements.LocalLanglands.Level
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
open NumberField LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
def IsoCond : Prop := ∀ (x : LF) n (V U : WD x n) f, V.Iso U → IsCond V f → IsCond U f
def MirabolicCongruenceSubgroupIsOpen : Prop := ∀ (x : LF) n l, ∃ U : Subgroup (x.G n), (U : Set (x.G n)) = MirabolicCongruenceSubgroup x n l ∧ IsOpen (U : Set (x.G n)) ∧
  U ≤ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) ∧ (l = 0 → U = SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))
def LocalGlobalFixedVectors : Prop := ∀ (K : Type) [Field K] [NumberField K] n (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (U : ∀ v : RamanujanSelberg.Pl K, Subgroup (AutomorphicComparison.GLv (Fin n) v)),
  (∀ v, IsOpen (U v : Set (AutomorphicComparison.GLv (Fin n) v)) ∧ U v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) →
  ((∀ v, ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ U v, (π.loc v).π k y = y) →
    ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ ∀ v, ∀ k ∈ U v, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ψ = ψ) ∧
  ∀ ψ ∈ π.fin, ψ ≠ 0 → ∀ v, (∀ k ∈ U v, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ψ = ψ) → ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ U v, (π.loc v).π k y = y
end WeilDeligneDictionary
