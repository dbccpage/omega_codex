import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.BlockChoiceDefs
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InertiaFamily
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InductiveData
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelBasePoints
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ChoiceOfForms
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.PureFirstLeg
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Main
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.Roots
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrder
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Determinant
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormsAreMeasures
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CurveOperators
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.CriticalRatio
open ArtinAllFields ArtinAllFields.EF ArtinSoluble RankInduction₂ LocalAtP
open Pat (OO)
open ArtinSoluble.L.Op (Witt)

theorem ratio {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W]
    [Algebra (Witt p) W] [MC.Ints p W] [MC.Fits p W] {D : Setting p} {A : D.Cls} (X : ParallelLoci.ParallelLociChoices W A)
    (𝒱 : ℕ → Ideal (𝔹 (OO W) D)) (j : X.𝔷.J) (s : Bool) :
    (X.ctx 𝒱).Ok → (X.ctx 𝒱).Bounded (Companions₂.zetaOfOperator (X.𝔷.𝔬 j) s) ((X.𝔷.𝔬 j).kind W s) ∧
      (X.ctx 𝒱).Faces (Companions₂.zetaOfOperator (X.𝔷.𝔬 j) s) ((X.𝔷.𝔬 j).kind W s) := fun ok =>
  have M := Rat.CompressionFaces.named (X := X.ctx 𝒱) X.𝔷 rfl j s
  have bd : (X.ctx 𝒱).Bounded (Companions₂.zetaOfOperator (X.𝔷.𝔬 j) s) ((X.𝔷.𝔬 j).kind W s) := fun {_ _} => M.bounded ok
  ⟨bd, M.faces ok X.input (ok.main ⟨X.ord⟩ (X.wit 0) (X.𝔷.𝔬 j) s bd)⟩

end ThetaMeasures.CriticalRatio
