import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def IsConstantExtensionOfDegree (ka : Type) {K : Type} [Field K] (K1 : IntermediateField K (HE.Cl K)) (f : ℕ) : Prop :=
  0 < f ∧ ∀ g : HE.GK K, g ∈ K1.fixingSubgroup ↔
    ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → g c = c

def PlaceLiesOver₄ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {K1 : IntermediateField K (HE.Cl K)}
    {ka1 : Type} [Field ka1] [Algebra ka1 K1] (w : B.HPlace ka1 K1) (v : B.HPlace ka K) : Prop :=
  w.1.comap (algebraMap K K1) = v.1

def HasPullbackValues {ka K : Type} [Field ka] [Field K] [Algebra ka K] {K1 : IntermediateField K (HE.Cl K)}
    {ka1 : Type} [Field ka1] [Algebra ka1 K1] {R : Type} [CommMonoid R]
    (pi : B.HPlace ka K → Kˣ) (M1 : Finset (B.HPlace ka1 K1)) (ch : Ide ka K →* Rˣ)
    (val : B.HPlace ka1 K1 → Rˣ) : Prop :=
  ∀ w, w ∉ M1 → ∀ v, PlaceLiesOver₄ w v → ∃ r : ℕ, Nat.card ka1 ^ w.deg = Nat.card ka ^ (v.deg * r) ∧
    val w = ch (piE pi (Finsupp.single v 1)) ^ r

def TameCharacterPullbackConstExt : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ), x0 ∉ M → x0.deg = 1 → 0 < n →
    ¬ p ∣ n → ∀ ch ∈ HeckeCharacterSet l M n, TrivAt x0 ch →
    ∃ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f ∧ FiniteDimensional K K1 ∧
    ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
      B.IsFunField ka1 K1 ∧ Nat.card ka1 = Nat.card ka ^ f ∧
      ∃ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) ∧
      ∃ M1 : Finset (B.HPlace ka1 K1), (∀ w, w ∈ M1 ↔ ∃ v ∈ M, PlaceLiesOver₄ w v) ∧
        HasEnoughConstants (ka := ka1) p M1 n ∧
        ∃ ch1 ∈ HeckeCharacterSet l M1 n, HasPullbackValues pi M1 ch (fun w => ch1 (piE pi1 (Finsupp.single w 1)))

def GaloisCharacterDescentConstExt : Prop :=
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
    ∃ et ∈ GaloisCharacterSet l M n, GalOf pi M ch et

theorem tameExistenceDescent_of (hG : TameCharacterPullbackConstExt) (hD : GaloisCharacterDescentConstExt) : TameExistenceDescent := by
  intro l p _ hp hlp hBig ka K _ _ _ _ _ hK pi hpi M x0 n hx0 hdeg hn hpn ch hch hT
  obtain ⟨f, K1, hCE, hfd, ka1, _, _, _, _, hK1, hcard, pi1, hpi1, M1, hM1, norms_le_uniformBound, ch1, hch1,
    hrel⟩ := hG l p hp hlp ka K hK pi hpi M x0 n hx0 hdeg hn hpn ch hch hT
  obtain ⟨et1, het1, hG1⟩ := hBig ka1 K1 hK1 pi1 hpi1 M1 n norms_le_uniformBound ch1 hch1
  exact hD l p hp hlp ka K hK pi hpi M n hn hpn ch hch f K1 hCE hfd ka1 hK1 hcard pi1 hpi1 M1 hM1
    ch1 hrel et1 het1 hG1

end FunctionFieldLFunctionRoots
end G
end PadicSections
