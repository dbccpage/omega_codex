import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement

noncomputable section

namespace PadicSections
namespace G

open B

def twistedFrobeniusTowerAut {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) (ga : towerGaloisGroup₂ k L A l S) (s : ℕ) :
    twT k L A l S ≃+* twT k L A l S :=
  (ph ^ s).trans ga.toRingEquiv

def LayerUnitCokernelBounded : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ (ga : towerGaloisGroup₂ k L A l S) (s : ℕ), 1 ≤ s → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    (∀ x, x ∈ IntermediateField.fixedField H → twistedFrobeniusTowerAut ph ga s x ∈ IntermediateField.fixedField H) →
    (∀ x, x ∈ IntermediateField.fixedField H →
      (twistedFrobeniusTowerAut ph ga s).symm x ∈ IntermediateField.fixedField H) →
    letI := layerConstantAlgebra H
    ∃ e : ℕ, ∀ c : ℕ, ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c),
      ∃ g ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∃ g₀ ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c),
        ((g₀ : towerLayerField H) : twT k L A l S) = (twistedFrobeniusTowerAut ph ga s).symm ((g : towerLayerField H) : twT k L A l S) ∧
        ∃ w : towerLayerField H, (f : towerLayerField H) ^ (l ^ e) =
          (g₀ : towerLayerField H) ^ (Q ^ s) * ((g⁻¹ : (towerLayerField H)ˣ) : towerLayerField H) * w ^ (l ^ c)

end G
end PadicSections

end
