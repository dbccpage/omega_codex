import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionTrivialAutomorphism.Defs

namespace PadicSections
namespace G

open PadicSections.B

def PowTrivialOnPrimaryTorsion : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (l : ℕ) (s : ConstantPreservingAut₃ k F),
    e2PicTriv l s → ∀ n, e2PicTriv l (e2PowK s n)

theorem e2PowK_apply {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (n : ℕ)
    (y : F) : (e2PowK s n).σ y = s.σ^[n] y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change s.σ ((e2PowK s n).σ y) = _
    rw [ih]

theorem aut_pow_over_constants {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (hs : e2OverK s) (n : ℕ) : e2OverK (e2PowK s n) := by
  intro a
  rw [e2PowK_apply]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hs]

theorem e2PowK_pow {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (m r : ℕ)
    (y : F) : (e2PowK (e2PowK s m) r).σ y = (e2PowK s (m * r)).σ y := by
  rw [e2PowK_apply, e2PowK_apply]
  have : (e2PowK s m).σ = (s.σ^[m] : F → F) := funext (e2PowK_apply s m)
  rw [show ((e2PowK s m).σ : F → F) = s.σ^[m] from this, ← Function.iterate_mul]

theorem e2_holds (hF : FunctionFieldAutFiniteOrder) (hP : TorsionTrivialAutPrimeOrderCase) (hW : PowTrivialOnPrimaryTorsion) : AutTrivialOnTorsionIsIdentity := by
  intro k F _ _ _ _ g l hff hg hg2 hl hlk s hs hpic
  obtain ⟨n, hn, hsn⟩ := hF k F g hff hg hg2 s hs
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
      have ht := hP k F g l (Nat.minFac n) hff hg hg2 hl hlk hr (e2PowK s m)
        (aut_pow_over_constants s hs m) (hW k F l s hpic m) (fun y => by
          rw [e2PowK_pow, mul_comm, ← hm]; exact hsn y)
      exact ih m hmn s hs hpic hm0 ht

end G
end PadicSections
