import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Multiplicativity

noncomputable section

open Polynomial

namespace PadicSections
namespace G

def KloostermanPolyCharacter {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) (f : F[X]) :
    AlgebraicClosure ℚ :=
  ψ (-(if 1 ≤ f.natDegree then f.coeff (f.natDegree - 1) else 0) - t * (f.coeff 1 / f.coeff 0)) *
    χ ((-1) ^ f.natDegree * f.coeff 0)

open Classical in
def KloostermanSumExtension {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) (m : ℕ) :
    AlgebraicClosure ℚ :=
  ∑ x ∈ FrobeniusPowFixedRoots F m,
    ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x + algebraMap F _ t * x⁻¹))) * χ (PreimageInBaseField (FrobeniusOrbitNorm F m x))

def KloostermanPrimeSumFormula : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar 2 ψ → IsOrderTwentyOneChar χ → ∀ t : F, t ≠ 0 → ∀ m : ℕ, 1 ≤ m →
    EffectiveDivisorNewtonIdentity.powSum (fun P : MonicIrreduciblePoly F => P.1.natDegree) (fun P => KloostermanPolyCharacter ψ χ t P.1) m =
      KloostermanSumExtension ψ χ t m

namespace KloostermanPolyCharacter

variable {F : Type} [Field F]

lemma lam_eq (ψ χ : F → AlgebraicClosure ℚ) (t : F) (f : F[X]) :
    KloostermanPolyCharacter ψ χ t f = ψ (-f.reverse.coeff 1 - t * (f.coeff 1 / f.coeff 0)) *
      χ ((-1) ^ f.natDegree * f.coeff 0) := by
  unfold KloostermanPolyCharacter
  rw [QuadraticPolyCharacterMul.a1_eq]

lemma coeff1_mul (f g : F[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [add_comm]

end KloostermanPolyCharacter

theorem kloostermanPolyCharacter_mul {F : Type} [Field F] {ψ χ : F → AlgebraicClosure ℚ} (t : F)
    (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (c0 : χ 0 = 0) (cmul : ∀ a b, χ (a * b) = χ a * χ b)
    (f g : F[X]) (hf : f.Monic) (hg : g.Monic) :
    KloostermanPolyCharacter ψ χ t (f * g) = KloostermanPolyCharacter ψ χ t f * KloostermanPolyCharacter ψ χ t g := by
  rw [KloostermanPolyCharacter.lam_eq, KloostermanPolyCharacter.lam_eq, KloostermanPolyCharacter.lam_eq,
    QuadraticPolyCharacterMul.rev_coeff1 f g hf hg, hf.natDegree_mul hg, Polynomial.mul_coeff_zero,
    KloostermanPolyCharacter.coeff1_mul]
  by_cases hf0 : f.coeff 0 = 0
  · simp [hf0, c0, cmul]
  by_cases hg0 : g.coeff 0 = 0
  · simp [hg0, c0, cmul]
  have e : (-1 : F) ^ (f.natDegree + g.natDegree) * (f.coeff 0 * g.coeff 0) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) := by ring
  rw [e, cmul]
  have e2 : -(f.reverse.coeff 1 + g.reverse.coeff 1) -
      t * ((f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0) / (f.coeff 0 * g.coeff 0)) =
      (-f.reverse.coeff 1 - t * (f.coeff 1 / f.coeff 0)) +
        (-g.reverse.coeff 1 - t * (g.coeff 1 / g.coeff 0)) := by
    field_simp
    ring
  rw [e2, hadd]
  ring

theorem kloostermanPolyCharacter_one {F : Type} [Field F] {ψ χ : F → AlgebraicClosure ℚ} (t : F)
    (h0 : ψ 0 = 1) (c1 : χ 1 = 1) : KloostermanPolyCharacter ψ χ t 1 = 1 := by
  unfold KloostermanPolyCharacter
  simp [h0, c1, Polynomial.coeff_one]

end G
end PadicSections
