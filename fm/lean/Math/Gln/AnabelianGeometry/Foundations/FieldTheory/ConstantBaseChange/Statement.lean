import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def placesOverSet₂ {K' : Type} [Field K'] {K2 K3 : IntermediateField K' (Cl K')} (hle : K2 ≤ K3)
    (S : Set (ValuationSubring K2)) : Set (ValuationSubring K3) :=
  {v | v ≠ ⊤ ∧ v.comap (IntermediateField.inclusion hle).toRingHom ∈ S}

def hasRationalPlaceData (p : ℕ) {K' : Type} [Field K'] {K2 K3 : IntermediateField K' (Cl K')}
    (hle : K2 ≤ K3) (X : Src K2) (T : Set (ValuationSubring K3)) : Prop :=
  (∀ (k : Type) [Field k] [Algebra k K3], Finite k → B.IsFunField k K3 →
    ∃ (y₀ : K3) (F₀ : Finset k) (th₀ : K3), IsMonogenicModelData k y₀ F₀ th₀ ∧ placesOverSet₂ hle X.S ∪ T = NonUnitPlacesOfTranslates k y₀ F₀) ∧
  ∀ jj : Fin X.J, ∃ ist : Idx X.J X.t, ((∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ jj ∧ ist = Sum.inl (j', 0)) ∧
    ∃ (b : ℕ) (y : K3), ((y : K3) : Cl K') ^ (p ^ b) = ((X.h ist : K2) : Cl K') ∧
    ∀ (k : Type) [Field k] [Algebra k K3], Finite k → B.IsFunField k K3 →
    ∃ (Fs : Finset k) (th : K3), IsMonogenicModelData k y Fs th ∧ placesOverSet₂ hle X.S ∪ T ⊆ NonUnitPlacesOfTranslates k y Fs ∧
    ∃ Kt : IntermediateField K3 (AlgebraicClosure K3), FiniteDimensional K3 Kt ∧
      IsGalois (IntermediateField.adjoin k {(algebraMap K3 Kt y)}) Kt ∧ B.IsFunField k Kt ∧
      (∃ tht : Kt, IsMonogenicModelData k (algebraMap K3 Kt y) Fs tht) ∧
      ∀ v ∈ NonUnitPlacesOfTranslates k (algebraMap K3 Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = Nat.card k

def ExistsRationalPlaceEnlargement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (X : Src K2),
    FiniteDimensional K' K2 → SrcAx p X → Free X →
    ∃ (K3 : IntermediateField K' (Cl K')) (hle : K2 ≤ K3), FiniteDimensional K' K3 ∧
      ∃ T : Set (ValuationSubring K3), T.Finite ∧ (∀ v ∈ T, v ≠ ⊤) ∧ hasRationalPlaceData p hle X T

end KummerReductionSourceData
end G
end PadicSections
