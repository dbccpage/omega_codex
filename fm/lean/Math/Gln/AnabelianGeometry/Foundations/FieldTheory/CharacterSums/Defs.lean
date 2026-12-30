import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

open Classical in
def PreimageInBaseField {F : Type} [Field F] (u : AlgebraicClosure F) : F :=
  if h : ∃ a : F, algebraMap F (AlgebraicClosure F) a = u then h.choose else 0

open Classical in
def FrobeniusPowFixedRoots (F : Type) [Field F] [Fintype F] (m : ℕ) : Finset (AlgebraicClosure F) :=
  ((X : (AlgebraicClosure F)[X]) ^ (Fintype.card F ^ m) - X).roots.toFinset

def FrobeniusOrbitTrace (F : Type) [Field F] [Fintype F] (m : ℕ) (u : AlgebraicClosure F) :
    AlgebraicClosure F :=
  ∑ i ∈ Finset.range m, u ^ (Fintype.card F ^ i)

def FrobeniusOrbitNorm (F : Type) [Field F] [Fintype F] (m : ℕ) (u : AlgebraicClosure F) :
    AlgebraicClosure F :=
  ∏ i ∈ Finset.range m, u ^ (Fintype.card F ^ i)

def TwistedQuadraticSumExtension {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (m : ℕ) :
    AlgebraicClosure ℚ :=
  ∑ x ∈ FrobeniusPowFixedRoots F m,
    ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x))) * χ (PreimageInBaseField (FrobeniusOrbitNorm F m x))

def QuadraticPolyCharacter {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (f : F[X]) :
    AlgebraicClosure ℚ :=
  let n := f.natDegree
  let a₁ : F := if 1 ≤ n then f.coeff (n - 1) else 0
  let a₂ : F := if 2 ≤ n then f.coeff (n - 2) else 0
  ψ (a₁ ^ 2 - 2 * a₂ - t₀ * a₁) * χ ((-1) ^ n * f.coeff 0)

abbrev MonicIrreduciblePoly (F : Type) [Field F] : Type := {f : F[X] // f.Monic ∧ Irreducible f}

open Classical in
def QuadraticFixedPointFormula : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar p ψ → IsFaithfulMulChar χ → ∀ t₀ : F, ∀ m : ℕ, 1 ≤ m →
    ∑ h : ShiftScaleGroup p F, QuadraticFamilyWeight p ψ χ h *
        (((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ) - (QuadraticFixedPointCount p t₀ m h : AlgebraicClosure ℚ)) =
      -(((p * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ)) * TwistedQuadraticSumExtension ψ χ t₀ m

def QuadraticPrimeSumFormula : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar p ψ → IsFaithfulMulChar χ → ∀ t₀ : F, ∀ m : ℕ, 1 ≤ m →
    EffectiveDivisorNewtonIdentity.powSum (fun P : MonicIrreduciblePoly F => P.1.natDegree) (fun P => QuadraticPolyCharacter ψ χ t₀ P.1) m =
      TwistedQuadraticSumExtension ψ χ t₀ m

def MonicPolyEulerProduct : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (R : Type) [CommRing R] (lam : F[X] → R),
    lam 1 = 1 → (∀ f g : F[X], f.Monic → g.Monic → lam (f * g) = lam f * lam g) →
    ∀ n : ℕ, EffectiveDivisorNewtonIdentity.effSum (fun P : MonicIrreduciblePoly F => P.1.natDegree) (fun P => lam P.1) n =
      ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree = n}, lam f

end G
end PadicSections
