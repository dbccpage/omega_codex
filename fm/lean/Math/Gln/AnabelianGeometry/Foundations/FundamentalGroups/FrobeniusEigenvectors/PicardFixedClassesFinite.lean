import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FrobeniusPeriods

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

theorem finite_frobenius_fixed_picZero {k F : Type} [Field k] [Field F] [Algebra k F] (hk : IsAlgClosed k)
    (hF : IsFunField k F) (hd : PlaceDegreeAutInvariant.{0}) {q : ℕ} (s : ConstantPreservingAut₃ k F)
    (hq : ∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q)
    (ho : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) :
    {y : PicardZero k F | PicardZero.push hd s y = y}.Finite := by
  have : IsAlgClosed k := hk
  have hp := ringChar_prime_of_frobenius s hq hs
  have : Fact (ringChar k).Prime := ⟨hp⟩
  obtain ⟨d, hd1, hqd⟩ := hq
  obtain ⟨t, ht⟩ := hF.1
  have hper : ∀ x : F, ∃ m : ℕ, 0 < m ∧ (⇑s.σ)^[m] x = x := fun x =>
    exists_iterate_eq_self_of_finite_orbit₂ (⇑s.σ) s.σ.injective x (ho x)
  choose m hm0 hm using hper
  set N := ∏ x ∈ t, m x with hN
  have hN0 : 0 < N := Finset.prod_pos fun x _ => hm0 x
  have hfixN : ∀ x ∈ t, (⇑s.σ)^[N] x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem m hx
    rw [hN, hr]
    exact (show Function.IsPeriodicPt (⇑s.σ) (m x) x from hm x).mul_const r
  have hc : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (ringChar k ^ d)) := by
    intro c; rw [hs, ← map_pow, hqd]
  have hfin := PadicSections.Y.frobenius_fixed_picZero_finite (ringChar k) k F hF (ConstantPreservingAutPowers.pow s N) (d * N)
    (Nat.mul_pos (by omega) hN0) (fun b => pow_apply_algebraMap_eq_frobenius s hc N b) (↑t) ht
    (fun x hx => by rw [constantPreservingAut_pow_apply₂]; exact hfixN x hx)
  refine hfin.subset fun y hy => ?_
  have hy' : PicardZero.push placeDegreeAutInvariant_holds s y = y := hy
  show PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow s N) y = y
  rw [pic0_push_autPow]
  exact Function.iterate_fixed hy' N

end G
end PadicSections

end
