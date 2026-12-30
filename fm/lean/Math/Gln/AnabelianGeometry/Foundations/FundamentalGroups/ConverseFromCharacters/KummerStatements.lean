import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G

open CapD GenusZeroPrimeToP ConverseFromCharacters GeometricGaloisSubgroup

def CharacterEquivariance : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∀ y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, y u ≠ 0) → EqY p S y →
    ∀ (m : ℕ), 1 ≤ m → ¬ p ∣ m → ∀ ch : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m) →* (HE.Cl K)ˣ,
    IsOpen (ch.ker : Set ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m)) →
    (∀ (g : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m)) (u : ValuationSubring (HE.Cl K)) (n : ℕ),
      u ∈ closurePlacesOffSet S → HE.Fr p (g : HE.GK K) u n → ((ch g : (HE.Cl K)ˣ) : HE.Cl K) = (y u : HE.Cl K) ^ ((p ^ n - 1) / m)) →
    (∀ g, ch g ^ m = 1) ∧
    (∀ (g : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m)) u, u ∈ closurePlacesOffSet S → HE.InertAt (g : HE.GK K) u → ch g = 1) ∧
    (∀ (s : HE.GK K) (g : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m))
      (hs : s * (g : HE.GK K) * s⁻¹ ∈ (⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m),
      ((ch ⟨_, hs⟩ : (HE.Cl K)ˣ) : HE.Cl K) = s ((ch g : (HE.Cl K)ˣ) : HE.Cl K)) ∧
    ∀ (h : ℕ), 1 ≤ h → ¬ p ∣ m * h →
      ∀ ch' : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) (m * h)) →* (HE.Cl K)ˣ,
      IsOpen (ch'.ker : Set ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) (m * h))) →
      (∀ (g : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) (m * h))) (u : ValuationSubring (HE.Cl K)) (n : ℕ),
        u ∈ closurePlacesOffSet S → HE.Fr p (g : HE.GK K) u n →
        ((ch' g : (HE.Cl K)ˣ) : HE.Cl K) = (y u : HE.Cl K) ^ ((p ^ n - 1) / (m * h))) →
      ∀ (g : ↥((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) (m * h)))
        (hg : (g : HE.GK K) ∈ (⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m),
        ch' g ^ h = ch ⟨_, hg⟩

def EquivariantCharacterKummerHilbert90 : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ (m : ℕ), 1 ≤ m → ¬ p ∣ m → ∀ ch0 : ↥(GeometricGaloisSubgroup₅ K p) →* (HE.Cl K)ˣ,
    IsOpen (ch0.ker : Set ↥(GeometricGaloisSubgroup₅ K p)) → (∀ g, ch0 g ^ m = 1) →
    (∀ (s : HE.GK K) (g : ↥(GeometricGaloisSubgroup₅ K p)) (hs : s * (g : HE.GK K) * s⁻¹ ∈ GeometricGaloisSubgroup₅ K p),
      ((ch0 ⟨_, hs⟩ : (HE.Cl K)ˣ) : HE.Cl K) = s ((ch0 g : (HE.Cl K)ˣ) : HE.Cl K)) →
    ∃ ro : HE.Cl K, ro ≠ 0 ∧ ∃ a : K, ro ^ m = algebraMap K (HE.Cl K) a ∧
      ∀ g : ↥(GeometricGaloisSubgroup₅ K p), (g : HE.GK K) ro = ((ch0 g : (HE.Cl K)ˣ) : HE.Cl K) * ro

def FrobeniusOnKummerRoot : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ (m n : ℕ) (ro a : HE.Cl K) (c0 c : HR.kF (K := K) p) (g : HE.GK K)
    (u : ValuationSubring (HE.Cl K)), 1 ≤ m → u ≠ ⊤ → ro ^ m = a →
    HasValueAtPlace₆ u a c0 → c0 ≠ 0 → HE.Fr p g u n → m ∣ p ^ n - 1 →
    g ro = (c : HE.Cl K) * ro → c = c0 ^ ((p ^ n - 1) / m)


def FrobeniusDensityExt : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∀ (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) → ∀ (α : Type) (f1 f2 : ↥H → α),
    IsLocallyConstant f1 → IsLocallyConstant f2 →
    (∀ (g : ↥H) (u : ValuationSubring (HE.Cl K)) (n : ℕ), u ∈ closurePlacesOffSet S → HE.Fr p (g : HE.GK K) u n → f1 g = f2 g) →
    f1 = f2

end G
end PadicSections
