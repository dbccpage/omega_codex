import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Kronecker

noncomputable section
namespace FiniteCoverTheory.Isolation
open Set Real Filter Module
variable {K : Type} [Field K] [Algebra ℝ K]

structure Scale (K : Type) where
  (t m : ℕ)
  β : Fin m → K → ℝ

structure HasScales (k : Subfield K) (l : Filter (Scale K)) : Prop where
  neBot : l.NeBot
  large (Q : ℕ) : ∀ᶠ σ : Scale K in l, Q ≤ σ.m ∧ Q ≤ σ.t ∧ Q * log σ.m ≤ σ.t
  small (x : K) : ∀ᶠ σ : Scale K in l, ∀ r, |σ.β r x| ≤ 2 ^ σ.m
  spread {ι : Type} [Fintype ι] {e : ι → K} : LinearIndependent k e →
    ∀ᶠ σ : Scale K in l, Spread σ.t (2 ^ (12 * σ.t * (σ.m * Fintype.card ι)))⁻¹ fun x : Fin σ.m × ι => σ.β x.1 (e x.2)
  smul (g : ℝ) (x : K) (Q : ℕ) : ∀ᶠ σ : Scale K in l, ∀ r, |σ.β r (g • x) - g * σ.β r x| ≤ (2 ^ (Q * σ.m * σ.t))⁻¹
  relation {ι : Type} [Fintype ι] {x : K} {e : ι → K} : x ∈ Submodule.span k (range e) → ∀ Q : ℕ,
    ∀ᶠ σ : Scale K in l, ∃ (q : ℕ) (c : ι → ℤ), 0 < q ∧ q ^ Q ≤ 2 ^ σ.t ∧ (∀ i, |c i| ^ Q ≤ 2 ^ σ.t) ∧
      ∀ r, |q * σ.β r x - ∑ i, c i * σ.β r (e i)| ≤ (2 ^ (Q * σ.m * σ.t))⁻¹

variable {k : Subfield K}

def DimLE (U : Submodule k K) (e : ℝ) : Prop := FiniteDimensional k U ∧ finrank k U ≤ e

def Nearly (g : ℝ) (S U : Submodule k K) (e : ℝ) : Prop := ∃ W, DimLE W e ∧ ∀ y ∈ S, g • y ∈ U ⊔ W

structure Words (k : Subfield K) where
  read : ℕ → ReadingData
  (n₀ n t : ℕ)
  kill : Submodule k K → Set ℝ

structure Realises (C : ℕ) (S : ℕ → Submodule k K) (L R₀ R : ℕ) (l : Filter (Words k)) : Prop where
  neBot : l.NeBot
  levels : ∀ᶠ w : Words k in l, (w.read 0).cap ≤ w.n₀ ∧ w.n₀ ≤ C * R₀ * (w.read 0).cap ∧ (w.read 0).Tame w.n₀ ∧ 2 * w.n₀ ≤ w.n ∧ w.n ≤ C * R * (w.read 0).cap
  long : ∀ Q ≥ (1 : ℝ), ∀ᶠ w : Words k in l, IsChain w.read L w.n Q⁻¹ ∧ (∀ j ≤ L, (w.read j).IsLong w.n Q) ∧
    Q ≤ w.n ∧ Q * log w.n ≤ w.t ∧ Q * w.t ≤ (w.read 0).cap
  silent {j U} {g e δ : ℝ} : Nearly g (S j) U (e * finrank k (S 0)) → C * e < δ → ∀ᶠ w : Words k in l, (w.read j).Silent (δ * (w.read 0).cap) (w.kill U) g
  sweep {U} : DimLE U (R₀ * finrank k (S 0)) → ∀ᶠ w : Words k in l, ∃ s : Fin ((w.n - w.n₀) / w.t + 2) → ℝ,
    (∀ i, |s i - 2 ^ (w.n₀ + i * w.t) / 2 ^ w.t| ≤ 2 ^ (w.n₀ / 2 : ℝ)) ∧ range (Push.long w.t s).u ⊆ w.kill U
  audible {j U} {g : ℝ} : DimLE U (R * finrank k (S 0)) → (∀ y ∈ S j, g • y ∈ U → y ∈ S (j + 1)) → ∀ Q, ∀ δ > (0 : ℝ), ∀ᶠ w : Words k in l, ∃ u : Push,
    u.IsLong w.n Q ∧ u.entropy = (w.read j).cap - (w.read (j + 1)).cap ∧ (∀ x, |u.u x| ≤ 2 ^ (w.n / 2 : ℝ)) ∧ range u.u ⊆ w.kill U ∧
      (w.read j).Audible (δ * (w.read 0).cap) u g

def Realisable (k : Subfield K) (C : ℕ) : Prop := ∀ (S : ℕ → Submodule k K) (L R₀ R : ℕ), Antitone S → S L = ⊥ → 0 < finrank k (S 0) →
  0 < R₀ → R₀ ≤ R → ∃ l, Realises C S L R₀ R l

end FiniteCoverTheory.Isolation
