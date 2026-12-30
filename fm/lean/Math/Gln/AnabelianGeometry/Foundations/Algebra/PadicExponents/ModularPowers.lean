import Mathlib
namespace PadicSections
noncomputable def PadicPowModPrimePower (l : ℕ) [Fact l.Prime] (q0 r a : ℕ) (la : ℤ_[l]) : ZMod (r ^ a) :=
  (q0 : ZMod (r ^ a)) ^
    (PadicInt.toZModPow ((orderOf (q0 : ZMod (r ^ a))).factorization l) la).val
def ModularPowersInfinitelyManyPrimes : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (q0 d : ℕ) (RR : Set ℕ) (a : ℕ → ℕ), RR.Infinite →
    (∀ r ∈ RR, r.Prime ∧ r ≠ l ∧ Nat.Coprime q0 r ∧ 1 ≤ a r ∧
      ∃ j, orderOf (q0 : ZMod (r ^ a r)) = l ^ j) →
    (∀ B : ℕ, {r ∈ RR | ¬ l ^ B ∣ orderOf (q0 : ZMod r)}.Finite) →
    ∀ (E : ∀ r, AddSubgroup (Fin d → ZMod (r ^ a r))) (u : ∀ r, Fin d → ZMod (r ^ a r)),
    (∀ et : ∀ r, Fin d → ZMod (r ^ a r), (∀ r ∈ RR, et r ∈ E r) →
      ∃ (la : ℤ_[l]) (h : Fin d → ℤ) (N : ℕ), h ≠ 0 ∧ 1 ≤ N ∧
        {r ∈ RR | (N : ZMod (r ^ a r)) • (u r + et r) ≠
          PadicPowModPrimePower l q0 r (a r) la • (fun i => (h i : ZMod (r ^ a r)))}.Finite) →
    {r ∈ RR | E r ≠ ⊥}.Finite
end PadicSections
