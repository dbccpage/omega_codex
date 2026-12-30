import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.PoleData
noncomputable section
open Classical
namespace PadicSections.G.ArtinSchreierGenusStatement02
open PadicSections.B PadicSections.G.Mv PadicSections.G.PoleData

def ArtinSchreierGenusGeTwo : Prop := ∀ (p : ℕ) (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X]
    [Algebra k X] [IsScalarTower k F X] [CharP k p] (V : HPlace k F) (f : F) (z : X),
    p.Prime → IsAlgClosed k → IsFunField k F → Pole p V f → z ^ p - z = algebraMap F X f →
    ∀ g : ℕ, IsGenus k (IntermediateField.adjoin F ({z} : Set X)) g → 2 ≤ g

end PadicSections.G.ArtinSchreierGenusStatement02
