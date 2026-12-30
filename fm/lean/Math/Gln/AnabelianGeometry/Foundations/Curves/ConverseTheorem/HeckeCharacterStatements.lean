import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.HeckeCharacters
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

namespace PadicSections
namespace G

open CapG GenusZeroPrimeToP ConverseFromCharacters

def GaloisCharOfRayClassChar : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → FunctionFieldLFunctionRoots.IsHecke M ch →
    ∃ et : HE.GK K →* (PadicAlgCl l)ˣ, FunctionFieldLFunctionRoots.GalOf pi M ch et

def GaloisCharOfRayClassCharCharP : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R : Type) [Field R] [IsAlgClosed R] [CharP R p],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : FunctionFieldLFunctionRoots.Ide ka K →* Rˣ),
    x0 ∉ M → x0.deg = 1 → FunctionFieldLFunctionRoots.IsHecke M ch →
    ∃ et : HE.GK K →* Rˣ, FunctionFieldLFunctionRoots.GalOf pi M ch et

def GaloisCharTransportOpenKernel : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ (S : Set (ValuationSubring K)) (n : ℕ) (ka' K' : Type) [Field ka']
    [Finite ka'] [Field K'] [Algebra ka' K'] [Algebra K K'] (j : K' →ₐ[K] HE.Cl K), IsConstantExtensionOfDegree₂ p n ka' K' j →
  ∀ (R : Type) [CommRing R] (pi : B.HPlace ka' K' → K'ˣ) (M : Finset (B.HPlace ka' K')),
    (∀ v ∈ M, v.1.comap (algebraMap K K') ∈ S) →
  ∀ (ch : FunctionFieldLFunctionRoots.Ide ka' K' →* Rˣ) (et : HE.GK K' →* Rˣ), FunctionFieldLFunctionRoots.GalOf pi M ch et →
  ∃ et' : ↥(RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1)) →* Rˣ,
    IsOpen (et'.ker : Set ↥(RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1))) ∧
    (∀ (g : ↥(RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1))) (u : ValuationSubring (HE.Cl K)), u ∈ closurePlacesOffSet S →
      HE.InertAt (g : HE.GK K) u → et' g = 1) ∧
    ∀ (g : ↥(RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1))) (u : ValuationSubring (HE.Cl K)) (v : B.HPlace ka' K'),
      u ∈ closurePlacesOffSet S → v.1 = u.comap (j : K' →+* HE.Cl K) → HE.Fr p (g : HE.GK K) u (n * v.deg) →
      et' g = ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single v 1))

def FrobeniusEqPowMulInertia : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Finite ka'] [Field K'] [Algebra ka' K']
    [Algebra K K'] (j : K' →ₐ[K] HE.Cl K), IsConstantExtensionOfDegree₂ p n ka' K' j →
  ∀ (g : HE.GK K), g ∈ RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1) → ∀ (u : ValuationSubring (HE.Cl K)) (n' : ℕ),
    u ≠ ⊤ → HE.Fr p g u n' → ∀ v : B.HPlace ka' K', v.1 = u.comap (j : K' →+* HE.Cl K) →
  ∃ (g0 i : HE.GK K) (a : ℕ), g0 ∈ RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1) ∧ i ∈ RootsOfUnityFixingSubgroup (K := K) (p ^ n - 1) ∧
    HE.Fr p g0 u (n * v.deg) ∧ HE.InertAt i u ∧ g = g0 ^ a * i ∧ n' = a * (n * v.deg)

end G
end PadicSections
