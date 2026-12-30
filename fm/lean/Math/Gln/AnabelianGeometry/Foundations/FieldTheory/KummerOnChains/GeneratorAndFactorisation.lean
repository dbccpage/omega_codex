import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.Statement

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR

def ExistsKummerGeneratorModPrime : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ ze : k, IsPrimitiveRoot ze l →
    ∀ ch : fx l a z →* Multiplicative (ZMod l), IsOpen (ch.ker : Set (fx l a z)) →
    ∃ y : MarkedLineTower l a, y ≠ 0 ∧
      ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) y = cM l a ze ^ (Multiplicative.toAdd (ch σ)).val * y

def FixedPowerFactorisationPrime : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ y : MarkedLineTower l a, y ≠ 0 →
    (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (y ^ l) = y ^ l) →
    ∃ (g : MarkedLineTower l a) (s : Finset k) (m : k → ℕ), g ≠ 0 ∧ (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) g = g) ∧
      (∀ c ∈ s, some c ∈ S) ∧ (∀ c, m c < l) ∧
      (y : AlgebraicClosure (RatFunc k)) ^ l = (g : AlgebraicClosure (RatFunc k)) ^ l *
        ∏ c ∈ s, (z - algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)) ^ (m c)

theorem chainFixerCharacterIsKummer_of (hK : ExistsKummerGeneratorModPrime) (hF : FixedPowerFactorisationPrime) : ChainFixerCharacterIsKummer := by
  intro k _ l n a hk hl hl0 hn ha z S hz ze hze ch hker
  obtain ⟨y, hy0, hy⟩ := hK k l n a hk hl hl0 hn ha z S hz ze hze ch hker
  have hfix : ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (y ^ l) = y ^ l := by
    intro σ
    rw [map_pow, hy σ, mul_pow, ← pow_mul, mul_comm _ l, pow_mul,
      show cM l a ze ^ l = 1 by
        rw [show cM l a ze ^ l = algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) (ze ^ l)) by
          simp [cM]]
        rw [hze.pow_eq_one, map_one, map_one], one_pow, one_mul]
  obtain ⟨g, s, m, hg0, hg, hs, hm, hyl⟩ := hF k l n a hk hl hl0 hn ha z S hz y hy0 hfix
  refine ⟨y / g, s, m, hs, hm, ?_, ?_⟩
  · have hg0' : (g : AlgebraicClosure (RatFunc k)) ≠ 0 := fun h => hg0 (Subtype.ext h)
    rw [IntermediateField.coe_div, div_pow, hyl, mul_div_cancel_left₀ _ (pow_ne_zero _ hg0')]
  · intro σ
    rw [map_div₀, hy σ, hg σ, mul_div_assoc]

end G
end PadicSections
