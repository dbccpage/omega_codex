import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.UnitCokernelStatement

noncomputable section

namespace PadicSections
namespace G

open B

def FrobeniusUnitCokernelBounded : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    ∀ (q : ℕ) (s : ConstantPreservingAut₃ k F), (∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d) →
      (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∀ S' : Set (HPlace k F), S'.Finite → (∀ V, HPlace.push s V ∈ S' ↔ V ∈ S') →
    ∀ l : ℕ, l.Prime → (l : k) ≠ 0 →
    ∃ e : ℕ, ∀ c : ℕ, ∀ f ∈ twUSet k F S' (l ^ c),
      ∃ g ∈ twUSet k F S' (l ^ c), ∃ g' ∈ twUSet k F S' (l ^ c), (g' : F) = s.σ g ∧
        ∃ w : F, (f : F) ^ (l ^ e) = (g : F) ^ q * ((g'⁻¹ : Fˣ) : F) * w ^ (l ^ c)

def LayerPlacesOverCuspsFinite : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      (layerPlaces₂ H).Finite

end G
end PadicSections

end
