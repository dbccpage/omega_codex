import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceWordRing
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoSurfaceStatement

namespace PadicSections
namespace MagnusFiltration

open Matrix

def SurfaceSymplecticForm {g : ℕ} {R : Type} [CommRing R] (s t : SL g → R) : R :=
  ∑ i : Fin g, (s (i, true) * t (i, false) - s (i, false) * t (i, true))

def zeroFirstPair {g : ℕ} {R : Type} [Zero R] (hg : 1 ≤ g) (s : SL g → R) : SL g → R :=
  fun i => if i.1 = ⟨0, hg⟩ then 0 else s i

def S2Adapted (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 2 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : Prop :=
  ∀ s t : SL g → ℤ_[p], SurfaceSymplecticForm (κ.symm s) (κ.symm t) =
    s (⟨0, by omega⟩, true) * t (⟨0, by omega⟩, false) -
      s (⟨0, by omega⟩, false) * t (⟨0, by omega⟩, true) +
    SurfaceSymplecticForm (κ.symm (zeroFirstPair (by omega) s)) (κ.symm (zeroFirstPair (by omega) t))

def RankTwoAdaptedLetters : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g) (e : Fin 2 → (SL g → ℤ_[p])),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
    ∃ κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]), S2Adapted p g (by omega) κ ∧
      κ (e 0) = Pi.single (⟨1, by omega⟩, true) 1 ∧ κ (e 1) = Pi.single (⟨1, by omega⟩, false) 1

def RankTwoWordData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 2 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g hg κ →
  ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod p) A) (D : WordData p A (SL g))
    (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A)
    (der : Matrix (SL g) (SL g) (ZMod p) → A →ₗ[ZMod p] A),
    D.x true = (⟨1, hg⟩, true) ∧ D.x false = (⟨1, hg⟩, false) ∧ IsUniversalSymplecticQuotient p g ψ ∧
    (∀ a, D.l a = ψ (letterCombination p (κ.symm (Pi.single a 1)))) ∧
    (∀ n (e : List (SL g)), D.pr n (ψ (freeAlgebraWord e)) = if e.length = n then ψ (freeAlgebraWord e) else 0) ∧
    (∀ n (c : FreeAlgebra ℤ (SL g)), 1 ≤ n → SHomog n c → SAddSq p c → ψ (freeAlgebraReduction p c) ∈ D.Lie) ∧
    (∀ M a, der M (D.l a) = ∑ b, M b a • D.l b) ∧
    (∀ M n f, D.pr n (der M f) = der M (D.pr n f)) ∧
    (∀ (c : ZMod p) n f, D.pr n (der (c • 1) f) = (c * n) • D.pr n f) ∧
    (∀ (M : Matrix (SL g) (SL g) (ZMod p)) (t : A) (Δ : A →ₗ[ZMod p] A),
      (∀ a b, Δ (a * b) = Δ a * b + a * Δ b) →
      (∀ a, Δ (D.l a) = der M (D.l a) + (t * D.l a - D.l a * t)) →
      ∀ f, Δ f = der M f + (t * f - f * t))

def SNormal {g : ℕ} (hg : 1 ≤ g) : List (SL g) → Prop
  | a :: b :: e => ¬ (a = (⟨0, hg⟩, false) ∧ b = (⟨0, hg⟩, true)) ∧ SNormal hg (b :: e)
  | _ => True

def SurfaceNormalWords : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 1 ≤ g) (w n : ℕ), 1 ≤ w →
    (∀ q : SurfaceWordRing p g w n, ∃ c : FreeAlgebra ℤ (SL g),
      (∀ e, ¬ SNormal hg e → wordCoeff c e = 0) ∧ SurfaceWordRing.mk p g w n c = q) ∧
    ∀ c : FreeAlgebra ℤ (SL g), (∀ e, ¬ SNormal hg e → wordCoeff c e = 0) →
      SurfaceWordRing.mk p g w n c = 0 → HasCoeffWeightGe p w n c

end MagnusFiltration
end PadicSections
