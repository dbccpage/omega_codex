import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.RigidityStep

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can

variable {K Q Z H H' σ : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype σ] (g : Matrix Q Q K) (G : Matrix (Q × H) (Q × H) K)

structure Base : Prop where
  ne : ∀ a b, a ≠ b → g a b ≠ 0
  minor : ∀ a a' b b', a ≠ a' → b ≠ b' → g a b * g a' b' ≠ g a b' * g a' b
  cycle : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → g a b * g b c * g c a ≠ g b a * g c b * g a c

def Tight : Prop := ∀ (ι : Type) [Fintype ι] (e : ι ↪ Q) (k : ℕ) (W : Submodule K (ι → K)),
  Module.finrank K W ≤ k → 2 * k + 2 ≤ Fintype.card ι → ∀ f : ι → H → K,
  (∀ i x, (fun j => ∑ y, G (e i, x) (e j, y) * f j y - f i x * g (e i) (e j)) ∈ W) →
  ∃ Y : Finset ι, Y.card ≤ k * Fintype.card H ∧ ∀ i ∉ Y, ∀ x y, f i x = f i y

def large (d : ℕ) : ℕ := 2 ^ d * (2 * d + 2)

def lineCountBound (r d : ℕ) : ℕ := 2000 * (r + 1) * d ^ 2

structure Good : Prop extends Sums g G where
  base : Base g
  large : large (Fintype.card H) ≤ Fintype.card Q
  spread : Spread G
  sep : Sep G
  sepT : Sep Gᵀ
  tight : ∀ g', pminor g' = pminor g → Tight g' G

structure Solved (a : Finset Q → K) (A : Finset (Q × H) → K) : Prop where
  matrix : ∃ g : Matrix Q Q K, pminor g = a
  inv : ∀ h : H, part (Prod.map id (h * ·)) A = A
  good : ∀ g, pminor g = a → ∃ G, pminor G = A ∧ Good g G

structure Step (φ : H' →* H) (a : Finset Q → K) (A : Finset (Q × H) → K) (A' : Finset (Q × H') → K)
    (b : σ → Finset (Q × H) → K) : Prop where
  surj : Function.Surjective φ
  prime : (Nat.card φ.ker).Prime
  large : large (Fintype.card H') ≤ Fintype.card Q
  matrix : ∃ M : Matrix _ _ K, pminor M = A'
  inv : ∀ h : H', part (Prod.map id (h * ·)) A' = A'
  one : ∀ s, b s ∅ = 1
  artin : ∀ t, ev A' (t ∘ Prod.map id φ) = ev A t * ∏ s, ev (b s) t
  moves : ∃ b' : σ × Finset (Q × H) → K, ∀ N : Matrix Q Q K, IsSkew id N → Spec (Sum.elim a b.uncurry) (Sum.elim (pminor N) b')
  linked : (∃ V : ValuationSubring K, (∀ J, a J ∈ V) ∧ (∀ J, A J ∈ V) ∧ (∀ J, A' J ∈ V) ∧ V.valuation (Nat.card φ.ker) < 1 ∧
      ∀ q q', q ≠ q' → 1 ≤ V.valuation (br a q q')) ∨ ∀ x y, x.1 ≠ y.1 → ∑ s, br (b s) x y ≠ 0

structure PassesThroughSplitInertPrimes (φ : H' →* H) (A : Finset ((Q ⊕ Z) × H) → K) (A' : Finset (Q × H' ⊕ Z × H) → K)
    (b : σ → Finset (Q × H) → K) : Prop where
  large : large (Fintype.card H) ≤ Fintype.card Z
  matrix : ∃ M : Matrix _ _ K, pminor M = A'
  inv : ∀ δ : φ.ker, part (Sum.map (Prod.map id (δ.1 * ·)) id) A' = A'
  artin : ∀ (t : Q × H → K) (u : Z × H → K), ev A' (Sum.elim (t ∘ Prod.map id φ) u) =
    ev A (Sum.elim t (fun z => Nat.card φ.ker * u z) ∘ Equiv.sumProdDistrib Q Z H) * ∏ s, ev (b s) t

def branch (ω : H →* ℤˣ) : Matrix Q Q K := of fun q q' => ∑ y, G (q, 1) (q', y) * (ω y : ℤ)

end ArtinSoluble.L.GaugeRigidity
