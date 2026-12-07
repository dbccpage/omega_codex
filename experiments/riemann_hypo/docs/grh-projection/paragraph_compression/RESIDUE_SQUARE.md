# Residue-class square: where the argument stops

## Strongest proved lemmas

GRH.HigherPower.per_prime_at_most_log {α : Type} (L : GRH.HigherPower.Law α) (p m x : Nat) (hp : 0 < p) (hm : p ^ m ≤ x)
  (hx : 1 ≤ x) : L.le (GRH.HigherPower.nsmul L.add L.zero m (L.log p)) (L.log x)
GRH.HigherPower.prime_slots (x : Nat) (ps : List Nat) (hN : ps.Nodup) (h1 : ∀ (p : Nat), p ∈ ps → 1 ≤ p)
  (hB : ∀ (p : Nat), p ∈ ps → p * p ≤ x) : ps.length ≤ x.sqrt
GRH.HigherPower.higher_power_majorant {α : Type} (L : GRH.HigherPower.Law α) (x : Nat) (hx : 2 ≤ x)
  (ps : List (Nat × Nat)) (contrib : Nat × Nat → α)
  (hterms : ∀ (t : Nat × Nat), t ∈ ps → 2 ≤ t.fst ∧ t.snd = GRH.HigherPower.higherCount t.fst x ∧ t.fst * t.fst ≤ x)
  (hchar : ∀ (t : Nat × Nat), t ∈ ps → L.le (contrib t) (GRH.HigherPower.nsmul L.add L.zero t.snd (L.log t.fst)))
  (hdistinct : (List.map Prod.fst ps).Nodup) :
  L.le (GRH.HigherPower.sumOf L.add L.zero (List.map contrib ps)) (L.sqrtLog x)
GRH.HigherPower.Law.floor_le_sqrt {α : Type} (self : GRH.HigherPower.Law α) (x : Nat) :
  self.le (GRH.HigherPower.nsmul self.add self.zero x.sqrt (self.log x)) (self.sqrtLog x)

## First unproved line

For every integer `q ≥ 1`, every Dirichlet character `χ` modulo `q`, and every real `x ≥ 2`,
`|∑_{p^k ≤ x, k ≥ 2} χ(p^k) log p| ≤ √x log x`.

## One next operation

From `|χ| ≤ 1`, bound each higher-power contribution by `m log p`: for every Dirichlet character `χ`, every prime `p`, and `m = higherCount p x`, the absolute value of `∑_{k ≥ 2, p^k ≤ x} χ(p^k) log p` is at most `m log p`. The analytic step is not discharged.

## Stop line

`GRH.DiagonalBudget.diagonal_fits` is the integer inequality `(x * (log₂ x) ^ 2) ^ k ≤ ((4 * k) ^ 2) ^ k * x ^ (k + 2)`. It does not state `∑_{p ≤ x} (log p) ^ 2`.

`GRH.ResidueCocycle.linear_pair_against_prime_support` is the equal-report pair: `d₂` of `A(m, n) = n - m` on `(0, 5, 6)` is `0`, the step at `5` is `1`, and `6` is not a prime power.

`GRH.AggregateLiftBudget.same_demand_different_presentation` compares presentation cost. `charge 1 1 0 [4]` equals `charge 1 1 0 [3, 1]`. This comparison does not locate a zero.

The distinct-prime same-class sum is a later cancellation. This argument stops before a theorem of the boxed square-sum, and before a theorem that every Dirichlet zero in the open strip has real part `1/2`. `CLAIM-RH` stays open.
