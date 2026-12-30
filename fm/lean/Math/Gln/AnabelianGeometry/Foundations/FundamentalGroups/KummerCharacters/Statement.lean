import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def kummerCharactersOfPuncturedLine : Prop :=
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (l : ℕ) [Fact l.Prime], (l : k') ≠ 0 →
  ∀ (n : ℕ), 3 ≤ n → ∀ a : Fin n → Option k', PtNorm a →
  ∃ (ζ : ℕ → k') (r : {i : Fin n // i.1 ≠ 2} → ℕ → MarkedLineTower l a)
    (ch : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l]),
    (∀ m, IsPrimitiveRoot (ζ m) (l ^ m)) ∧ (∀ m, ζ (m + 1) ^ l = ζ m) ∧
    (∀ i c, a i.1 = some c → ∀ m, r i m ^ (l ^ m) = tM l a - cM l a c) ∧
    (∀ i m, r i (m + 1) ^ l = r i m) ∧
    (∀ i (σ : MarkedLineGaloisGroup l a) m, σ (r i m) =
      cM l a (ζ m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch i σ))).val) * r i m) ∧
    Function.Surjective (fun σ : MarkedLineGaloisGroup l a => fun i => PadicInt.toZMod (Multiplicative.toAdd (ch i σ))) ∧
    (∀ χ : MarkedLineGaloisGroup l a →* Multiplicative (ZMod l), IsOpen (χ.ker : Set (MarkedLineGaloisGroup l a)) →
      ∃ v : {i : Fin n // i.1 ≠ 2} → ZMod l, ∀ σ,
        Multiplicative.toAdd (χ σ) = ∑ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i σ))) ∧
    ∀ (j : Fin n) (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)),
      twOverSet k' (RatFunc k') {V | OverPt (a j) V} _ W.1 →
      ∀ σ ∈ twStab W, ∃ e : ℤ_[l],
        (∀ i, Multiplicative.toAdd (ch i σ) = if j.1 = 2 ∨ i.1 = j then e else 0) ∧
        (σ ≠ 1 → e ≠ 0) ∧
        (IsUnit e ↔ (Subgroup.zpowers σ).topologicalClosure = twStab W)

end HR
end G
end PadicSections
