import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.FieldsBelow
open GeneralLinearForms.SatakeSystemBackground

def OvN {k : Type} [Field k] [NumberField k] (N : ℕ) (S : Finset (Pl k)) : Prop :=
  N ≠ 0 ∧ 6 * discr k ∣ N ∧ ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal
def StAt {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) : Prop :=
  (∀ (f : Form k) (a : Pl k → Multiset ℂ), Par f S a → ∃ Y : RealIsobaricSum K, ∀ w ∉ S',
    Y.HasIsobaricSatakeParameters w ((a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))) ∧
  ∀ (f : Form K) (b : Pl K → Multiset ℂ), Par f S' b → ∃ Y : RealIsobaricSum k, ∀ v ∉ S,
    Y.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))
abbrev NumberFieldClass := ∀ (k : Type) [Field k] [NumberField k], Prop
def ProductsExactOffLevelPlaces (k : Type) [Field k] [NumberField k] : Prop := ∀ (N : ℕ) (S : Finset (Pl k)), OvN N S → ProductsExactOff S
def StF (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] : Prop := ∀ (N : ℕ) (S : Finset (Pl k)) (S' : Finset (Pl K)), OvN N S → OvN N S' → StAt S S'
def IsSolubleOrLowDegreeStep (d : ℕ) (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] : Prop := (IsGalois k K ∧ Group.IsSolvable Gal(K/k)) ∨ Module.finrank k K ≤ d
def TransfersAlongSteps (d : ℕ) : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], IsSolubleOrLowDegreeStep d k K → StF k K
def TransfersInClass (C : NumberFieldClass) : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], C k → C K → StF k K
def Wide (d : ℕ) : NumberFieldClass := fun L _ _ => ∀ C : NumberFieldClass, (∀ (k : Type) [Field k] [NumberField k], IsTotallyReal k ∨ IsCMField k → C k) → (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], IsSolubleOrLowDegreeStep d k K → C k → C K) → C L
def Up (C : NumberFieldClass) : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C k → C K
def IsClosedUnderSolubleSteps (C : NumberFieldClass) : Prop := (∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], C L) ∧ Up C
def IsSolubleClosedTransferClass (C : NumberFieldClass) : Prop := Up C ∧ (∀ (k : Type) [Field k] [NumberField k], C k → ProductsExactOffLevelPlaces k) ∧ ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], C k → (Module.finrank k K).Prime → StF k K
def LastWide : Prop := LiftsAndProducts → ∀ d ≤ 4, TransfersAlongSteps d → IsSolubleClosedTransferClass (Wide d)
def LastEv : Prop := LiftsAndProducts → ∀ C : NumberFieldClass, IsClosedUnderSolubleSteps C → TransfersInClass C → IsSolubleClosedTransferClass C

end GeneralLinearForms.FieldsBelow
