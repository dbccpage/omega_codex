import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Pieces

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Set

variable {I : Index} {X : Primes}

structure MarkedPrimeParameters (I : Index) (X : Primes) where
  P : I.K
  ℓ : I.K
  w : I.K
  primes : PrimeSet I
  good : ∀ p ∈ primes, p.Has X.Good
  large (n : ℕ) : n ≤ ℓ
  mild (n : ℕ) : ℓ ^ n ≤ P
  logU_le : I.logU ^ 11 ≤ P ^ 10
  one_le_w : 1 ≤ w
  wide : P ^ 3 ≤ w.log ^ 4
  subset : ∀ p ∈ primes, p ∈ PrimeSet.window P
  few : primes.IsSparsePrimeSet
  logCard_le : primes.logCard ≤ (ℓ * w / P).log

abbrev MarkedPrimeParameters.B (L : MarkedPrimeParameters I X) : Marking X Unit (int I) := .dvd L.primes L.good 1

structure MarkedPrimeParameters.Efficient (L : MarkedPrimeParameters I X) (T : Theory I X) : Prop where
  h1_le {w} : w ∈ Icc (L.w / 2) (2 * L.w) → T.h1 L.B w L.P⁻¹ ≤ L.ℓ
  h1_le_add {w w' u} : L.w / 2 ≤ w → w ≤ w' → w' ≤ 2 * L.w → L.P⁻¹ ≤ u →
    T.h1 L.B w u ≤ T.h1 L.B w' u + L.ℓ * (w' - w) / L.w
  h1_anti {w w' u} : L.w / 2 ≤ w → w ≤ w' → w' ≤ 2 * L.w → L.P⁻¹ ≤ u →
    T.h1 L.B w' u ≤ T.h1 L.B w u + L.ℓ * (w' - w) / L.w
  bezout {N : I.Z} {w w' u} (ξ) : N ≠ 0 → L.w / 2 ≤ w → w + N.size ≤ w' → w' ≤ 2 * L.w → L.P⁻¹ ≤ u →
    T.rk.gap (T.gen.β w') (N • T.gen.β w ⊔ T.piece L.B w' ξ u) ≤ L.ℓ * (w' - w) / L.w * u⁻¹
  bezout_at {N : I.Z} {w w' u p} {Δ : I.K} (ξ) : N ≠ 0 → L.w / 2 ≤ w → w + N.size ≤ w' → w' ≤ 2 * L.w → L.P⁻¹ ≤ u →
    p ∉ L.primes → 0 < Δ → (T.marking₂ p none (ξ + Δ.log)).gap (T.loc.β w') (N • T.loc.β w ⊔ T.hat (T.piece L.B w' ξ u)) ≤
      L.ℓ * (w' - w) / L.w * (Δ⁻¹ + u⁻¹)
  killer {w} : w ∈ Icc (L.w / 2) (2 * L.w) → (PrimeSet.window L.P).family.Most 0 fun p =>
    ∃ N : I.Z, N ≠ 0 ∧ N.size ≤ L.ℓ * L.P ∧
      ∀ ξ, (T.marking₂ p none (ξ - I.logU)).gap (N • T.loc.β (w - L.ℓ * L.P)) (T.hat (T.piece L.B w ξ 100⁻¹)) = 0
  killer_deep {w} {η : I.K} : w ∈ Icc (L.w / 2) (2 * L.w) → η ∈ Ioc 0 1 → (PrimeSet.window L.P).family.Most 0 fun p =>
    ∃ N : I.Z, N ≠ 0 ∧ N.size ≤ L.ℓ * L.P ∧ (T.marking₂ p none (η ^ 2 * L.P / (L.ℓ * L.w)).log).gap
      (N • T.loc.β (w - L.ℓ * L.P)) (T.hat (T.piece L.B w 0 100⁻¹)) ≤ L.ℓ * η
  generates {w} : w ∈ Icc (L.w / 2) (2 * L.w) →
    ∃ N : I.Z, N.size + L.ℓ = w ∧ T.gen.β w ≤ N • T.gen.β L.ℓ ⊔ T.piece L.B w 0 100⁻¹
  narrow {w} : w ∈ Icc (L.w / 2) (2 * L.w) → T.rk.gap (T.gen.β w) (T.gen.β (L.ℓ * L.P) ⊔ T.piece L.B w 0 100⁻¹) ≤ L.P⁻¹
  independent {w} : w ∈ Icc L.w (3 / 2 * L.w) → ∃ u ∈ Icc (20⁻¹ : I.K) 10⁻¹, ∀ η ∈ Icc L.P⁻¹ 1, ∀ j : I.N, j ≤ 2 * L.P →
    ∀ Z ≤ T.gen.β w, (∀ i < j, j + 8 * η.log ≤ (i : I.K) → Z ≤ T.piece L.B w i u) →
      T.rk.gap Z (((T.gen.β w).iInf j fun i => T.piece L.B w i u) ⊔ T.piece L.B w j u) ≤ L.ℓ * η

structure Leg (T : Theory I X) (ε : I.K) extends MarkedPrimeParameters I X, toMarkedPrimeParameters.Efficient T where
  u : I.K
  u' : I.K
  μ : I.K
  le_u : 1 - ε ≤ u
  u_add_le : u + ℓ⁻¹ ≤ u'
  u'_le : u' ≤ 1
  corank_eq : T.corank toMarkedPrimeParameters.B (w + P ^ 4) 0 u' = μ
  le_μ : ℓ⁻¹ ≤ μ
  corank_le : T.corank toMarkedPrimeParameters.B w 0 u ≤ (1 + ε) * μ
  primary {θ} : θ = 1 ∨ θ = P ^ 2 → (PrimeSet.window P).family.mean (fun p =>
    (T.marking₂ p none (θ * P / (ℓ * w)).log).gap (p.pow θ • T.loc.β w) (T.hat (T.piece toMarkedPrimeParameters.B (w + P ^ 4) 0 u'))) ≤ ε * μ

def DivisibilityMarkingTheorem : Prop := ∀ (X : Primes) (A : Arithmetic X) (n : ℕ), 0 < n → ∃ I, Nonempty (Leg (A.theory I) (n : I.K)⁻¹)

end FiniteCoverTheory.DivisibilityMarkings
