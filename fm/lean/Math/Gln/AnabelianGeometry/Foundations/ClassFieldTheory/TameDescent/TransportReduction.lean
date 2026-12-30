import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def GaloisCharacterDescentSubgroup : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), 0 < n → (¬ p ∣ n ∨ M = ∅) →
  ∀ ch ∈ HeckeCharacterSet l M n,
  ∀ (H : Subgroup (HE.GK K)) (et0 : HE.GK K →* (PadicAlgCl l)ˣ), et0.ker = H →
    IsOpen (H : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1) →
  ∀ et1 : H →* (PadicAlgCl l)ˣ, IsOpen ((et1.ker : Subgroup H) : Set H) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i : H, HE.InertAt (i : HE.GK K) w → et1 i = 1) →
    (∀ h, et1 h ^ n = 1) →
    (∀ x : B.HPlace ka K, x ∉ M → ∀ F, IsFrobeniusOverPlace x F → ∀ (r : ℕ) (hr : F ^ r ∈ H),
      et1 ⟨F ^ r, hr⟩ = ch (piE pi (Finsupp.single x 1)) ^ r) →
    ∃ et ∈ GaloisCharacterSet l M n, GalOf pi M ch et

def DescentTransportFixingGroup : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), 0 < n → ¬ p ∣ n → ∀ ch ∈ HeckeCharacterSet l M n,
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1],
    B.IsFunField ka1 K1 → Nat.card ka1 = Nat.card ka ^ f →
  ∀ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) →
  ∀ M1 : Finset (B.HPlace ka1 K1), (∀ w, w ∈ M1 ↔ ∃ v ∈ M, PlaceLiesOver₄ w v) →
  ∀ ch1 : Ide ka1 K1 →* (PadicAlgCl l)ˣ,
    HasPullbackValues pi M1 ch (fun w => ch1 (piE pi1 (Finsupp.single w 1))) →
  ∀ et1 ∈ GaloisCharacterSet l M1 n, GalOf pi1 M1 ch1 et1 →
    ∃ et0 : HE.GK K →* (PadicAlgCl l)ˣ, et0.ker = K1.fixingSubgroup ∧
      IsOpen ((K1.fixingSubgroup : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1) ∧
    ∃ et1' : K1.fixingSubgroup →* (PadicAlgCl l)ˣ,
      IsOpen ((et1'.ker : Subgroup K1.fixingSubgroup) : Set K1.fixingSubgroup) ∧
      (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
        ∀ i : K1.fixingSubgroup, HE.InertAt (i : HE.GK K) w → et1' i = 1) ∧
      (∀ h, et1' h ^ n = 1) ∧
      ∀ x : B.HPlace ka K, x ∉ M → ∀ F, IsFrobeniusOverPlace x F → ∀ (r : ℕ) (hr : F ^ r ∈ K1.fixingSubgroup),
        et1' ⟨F ^ r, hr⟩ = ch (piE pi (Finsupp.single x 1)) ^ r

theorem cFDDesc1_of (hT : DescentTransportFixingGroup) (hG : GaloisCharacterDescentSubgroup) : GaloisCharacterDescentConstExt := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M n hn hpn ch hch f K1 hCE hfd ka1 _ _ _ _ hK1 hcard
    pi1 hpi1 M1 hM1 ch1 hrel et1 het1 hG1
  obtain ⟨et0, hker, hop, hin, et1', ho1, hu1, hn1, hr1⟩ := hT l p hp hlp ka K hK pi hpi M n hn hpn
    ch hch f K1 hCE hfd ka1 hK1 hcard pi1 hpi1 M1 hM1 ch1 hrel et1 het1 hG1
  exact hG l p hp hlp ka K hK pi hpi M n hn (Or.inl hpn) ch hch _ et0 hker hop hin et1' ho1 hu1 hn1 hr1

theorem tameExistenceDescent_of2 (hG : TameCharacterPullbackConstExt) (hT : DescentTransportFixingGroup) (hD : GaloisCharacterDescentSubgroup) : TameExistenceDescent :=
  tameExistenceDescent_of hG (cFDDesc1_of hT hD)

end FunctionFieldLFunctionRoots
end G
end PadicSections
