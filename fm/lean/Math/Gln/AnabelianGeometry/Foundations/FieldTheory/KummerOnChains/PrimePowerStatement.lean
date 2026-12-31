import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.GeneratorAndFactorisation

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR

def ChainFixerCharacterKummerPrimePow : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ b N : ℕ, 1 ≤ b → N = l ^ b →
    ∀ ze : k, IsPrimitiveRoot ze N →
    ∀ ch : fx l a z →* Multiplicative (ZMod N), IsOpen (ch.ker : Set (fx l a z)) →
    ∃ (y : MarkedLineTower l a) (s : Finset k) (m : k → ℕ), (∀ c ∈ s, some c ∈ S) ∧ (∀ c, m c < N) ∧
      (y : AlgebraicClosure (RatFunc k)) ^ N =
        ∏ c ∈ s, (z - algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)) ^ (m c) ∧
      ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) y = cM l a ze ^ (Multiplicative.toAdd (ch σ)).val * y

def ExistsKummerGeneratorModPrimePow : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ b N : ℕ, 1 ≤ b → N = l ^ b →
    ∀ ze : k, IsPrimitiveRoot ze N →
    ∀ ch : fx l a z →* Multiplicative (ZMod N), IsOpen (ch.ker : Set (fx l a z)) →
    ∃ y : MarkedLineTower l a, y ≠ 0 ∧
      ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) y = cM l a ze ^ (Multiplicative.toAdd (ch σ)).val * y

def FixedPowerFactorisationPrimePow : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ b N : ℕ, 1 ≤ b → N = l ^ b → ∀ y : MarkedLineTower l a, y ≠ 0 →
    (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (y ^ N) = y ^ N) →
    ∃ (g : MarkedLineTower l a) (s : Finset k) (m : k → ℕ), g ≠ 0 ∧ (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) g = g) ∧
      (∀ c ∈ s, some c ∈ S) ∧ (∀ c, m c < N) ∧
      (y : AlgebraicClosure (RatFunc k)) ^ N = (g : AlgebraicClosure (RatFunc k)) ^ N *
        ∏ c ∈ s, (z - algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)) ^ (m c)

theorem chainFixerCharacterKummerPrimePow_of (hK : ExistsKummerGeneratorModPrimePow) (hF : FixedPowerFactorisationPrimePow) : ChainFixerCharacterKummerPrimePow := by
  intro k _ l n a hk hl hl0 hn ha z S hz b N hb hN ze hze ch hker
  obtain ⟨y, hy0, hy⟩ := hK k l n a hk hl hl0 hn ha z S hz b N hb hN ze hze ch hker
  have hfix : ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (y ^ N) = y ^ N := by
    intro σ
    rw [map_pow, hy σ, mul_pow, ← pow_mul, mul_comm _ N, pow_mul,
      show cM l a ze ^ N = 1 by
        rw [show cM l a ze ^ N = algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) (ze ^ N)) by
          simp [cM]]
        rw [hze.pow_eq_one, map_one, map_one], one_pow, one_mul]
  obtain ⟨g, s, m, hg0, hg, hs, hm, hyl⟩ := hF k l n a hk hl hl0 hn ha z S hz b N hb hN y hy0 hfix
  refine ⟨y / g, s, m, hs, hm, ?_, ?_⟩
  · have hg0' : (g : AlgebraicClosure (RatFunc k)) ≠ 0 := fun h => hg0 (Subtype.ext h)
    rw [IntermediateField.coe_div, div_pow, hyl, mul_div_cancel_left₀ _ (pow_ne_zero _ hg0')]
  · intro σ
    rw [map_div₀, hy σ, hg σ, mul_div_assoc]

theorem chainFixerCharacterIsKummer_of_b (h : ChainFixerCharacterKummerPrimePow) : ChainFixerCharacterIsKummer := by
  intro k _ l n a hk hl hl0 hn ha z S hz ze hze ch hker
  exact h k l n a hk hl hl0 hn ha z S hz 1 l le_rfl (pow_one l).symm ze hze ch hker

theorem existsKummerGeneratorModPrime_of_b (h : ExistsKummerGeneratorModPrimePow) : ExistsKummerGeneratorModPrime := by
  intro k _ l n a hk hl hl0 hn ha z S hz ze hze ch hker
  exact h k l n a hk hl hl0 hn ha z S hz 1 l le_rfl (pow_one l).symm ze hze ch hker

theorem fixedPowerFactorisationPrime_of_b (h : FixedPowerFactorisationPrimePow) : FixedPowerFactorisationPrime := by
  intro k _ l n a hk hl hl0 hn ha z S hz y hy0 hfix
  exact h k l n a hk hl hl0 hn ha z S hz 1 l le_rfl (pow_one l).symm y hy0 hfix

end G
end PadicSections
