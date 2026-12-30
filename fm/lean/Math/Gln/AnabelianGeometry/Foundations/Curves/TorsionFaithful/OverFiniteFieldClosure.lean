import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.ReductionToPrimeOrder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G

open PadicSections.B

def AutFiniteOrderOverFpBar : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ),
    V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g → 2 ≤ g → ∀ s : ConstantPreservingAut₃ k F, e2OverK s →
      ∃ n : ℕ, 0 < n ∧ ∀ y : F, (e2PowK s n).σ y = y

def PrimeOrderTorsionTrivialAutOverFpBar : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ) (l r : ℕ),
    V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g → 2 ≤ g → l.Prime → (l : k) ≠ 0 →
    r.Prime → ∀ s : ConstantPreservingAut₃ k F, e2OverK s → e2PicTriv l s → (∀ y : F, (e2PowK s r).σ y = y) →
      ∀ y : F, s.σ y = y

def TorsionTrivialAutOverFpBar : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ) (l : ℕ),
    V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g → 2 ≤ g → l.Prime → (l : k) ≠ 0 →
    ∀ s : ConstantPreservingAut₃ k F, e2OverK s → e2PicTriv l s → ∀ y : F, s.σ y = y

theorem torsionTrivialAut_of_finite_of_prime_of_pow (hF : AutFiniteOrderOverFpBar) (hP : PrimeOrderTorsionTrivialAutOverFpBar) (hW : PowTrivialOnPrimaryTorsion) : TorsionTrivialAutOverFpBar := by
  intro k F _ _ _ _ g l hk hff hg hg2 hl hlk s hs hpic
  obtain ⟨n, hn, hsn⟩ := hF k F g hk hff hg hg2 s hs
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      intro y
      have := hsn y
      rwa [e2PowK_apply] at this
    · have hr : (Nat.minFac n).Prime := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; omega
        · exact h
      have hmn : m < n := by
        have h2 := hr.two_le
        rw [hm]; nlinarith
      have ht := hP k F g l (Nat.minFac n) hk hff hg hg2 hl hlk hr (e2PowK s m)
        (aut_pow_over_constants s hs m) (hW k F l s hpic m) (fun y => by
          rw [e2PowK_pow, mul_comm, ← hm]; exact hsn y)
      exact ih m hmn s hs hpic hm0 ht

end G
end PadicSections
