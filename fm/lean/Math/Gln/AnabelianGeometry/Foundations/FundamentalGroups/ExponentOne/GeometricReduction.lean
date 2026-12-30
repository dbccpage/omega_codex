import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.Reduction

noncomputable section

namespace PadicSections
namespace G

def AutomorphismDegreeUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (g : HE.GK E) (x y : ProfiniteInteger),
    ActsOnConstantsWithDegree p g x → ActsOnConstantsWithDegree p g y → ∀ n : ℕ+, x.1 n = y.1 n

def FiniteDegreesAtLargePrimes : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∃ T : Finset ℕ, (∀ d ∈ T, 0 < d) ∧ ∃ N : ℕ, ∀ r : ℕ, r.Prime → N < r →
      ∀ n : ℕ+, (n : ℕ) = orderOf (p : ZMod r) → ∃ (ph : HE.GK K') (d : ℕ), d ∈ T ∧
        ActsOnConstantsWithDegree p ph (ProfiniteInteger.ofNat d) ∧ ∃ e : ProfiniteInteger, ActsOnConstantsWithDegree p (th ph) e ∧
          (p : ZMod r) ^ d = (p : ZMod r) ^ (e.1 n).val

private theorem natCast_mul_sub_one_eq_zero_of_pow_eq (p r d m : ℕ) (hm : m = orderOf (p : ZMod r)) (hm0 : 0 < m) (x a : ZMod m)
    (hpow : (p : ZMod r) ^ d = (p : ZMod r) ^ x.val) (hu : a * x = (d : ZMod m)) :
    (d : ZMod m) * (a - 1) = 0 := by
  have hmod0 : d ≡ x.val [MOD orderOf (p : ZMod r)] :=
    (orderOf_pos_iff.mp (hm ▸ hm0)).pow_eq_pow_iff_modEq.mp hpow
  rw [← hm] at hmod0
  have : NeZero m := ⟨hm0.ne'⟩
  have hed : x = (d : ZMod m) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod0, ZMod.natCast_zmod_val]
  rw [hed] at hu
  rw [mul_sub, mul_comm, hu, mul_one, sub_self]

theorem exponentCongruenceModOrder_of_finiteDegrees (hU : AutomorphismDegreeUnique) (hT : FiniteDegreesAtLargePrimes) :
    ExponentCongruenceModOrder := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  obtain ⟨T, hParameterPos, N, hNr⟩ := hT hC hN hH h0 p l hl hpl F K' hK th a hin
  refine ⟨T.prod id, Finset.prod_pos (fun d hd => hParameterPos d hd), N, ?_⟩
  intro r hr hNr' n hn
  obtain ⟨ph, d, hdT, hph, e, he, hpow⟩ := hNr r hr hNr' n hn
  have hae : ActsOnConstantsWithDegree p ph (ProfiniteInteger.mul a e) := hin.deg ph e he
  have hu : (ProfiniteInteger.mul a e).1 n = (ProfiniteInteger.ofNat d).1 n := hU p K' ph _ _ hae hph n
  have hd0 : (d : ZMod n) * (a.1 n - 1) = 0 :=
    natCast_mul_sub_one_eq_zero_of_pow_eq p r d n hn n.pos (e.1 n) (a.1 n) hpow hu
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem id hdT
  have hk' : T.prod id = d * k := hk
  rw [hk', Nat.cast_mul, mul_comm (d : ZMod n) (k : ZMod n), mul_assoc, hd0, mul_zero]

end G
end PadicSections
