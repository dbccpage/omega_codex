import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace TwistFrobeniusPower

open HE

variable {K : Type} [Field K] {p : ℕ}

theorem autK_map_pow [Fact p.Prime] [CharP (Cl K) p] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si')
    {x : Cl K} (hx : x ∈ kSet (K := K) p) : ∀ n : ℕ, si (x ^ n) = si x ^ n
  | 0 => by simpa using h.2.2.2.1
  | n + 1 => by
    rw [pow_succ, (h.2.2.2.2 _ (pow_of_mem_kSet p hx n) _ hx).2, autK_map_pow h hx n, pow_succ]

theorem pow_mod_exp {R : Type} [Monoid R] {x : R} {a : ℕ} (hx : x ^ (p ^ a) = x) (n : ℕ) :
    x ^ (p ^ n) = x ^ (p ^ (n % a)) := by
  conv_lhs => rw [← Nat.div_add_mod n a, pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_pow_eq_self hx (n / a)]

def fixF (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (a : ℕ) : Subfield (Cl K) :=
  (iterateFrobenius (Cl K) p a).eqLocusField (RingHom.id _)

theorem mem_fixF [Fact p.Prime] [CharP (Cl K) p] {a : ℕ} {x : Cl K} :
    x ∈ fixF K p a ↔ x ^ (p ^ a) = x := by
  show iterateFrobenius (Cl K) p a x = x ↔ _
  rw [iterateFrobenius_def]

theorem fixF_finite [Fact p.Prime] [CharP (Cl K) p] {a : ℕ} (ha : 0 < a) : Finite (fixF K p a) := by
  have h1 : 1 < p ^ a := Nat.one_lt_pow ha.ne' (Fact.out : p.Prime).one_lt
  refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot
    (FiniteField.X_pow_card_sub_X_ne_zero (Cl K) h1)).subset ?_)
  intro x hx
  have := mem_fixF.1 hx
  simp [this]

theorem frob_pow [hp : Fact p.Prime] [CharP (Cl K) p] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si')
    {a : ℕ} (ha : 0 < a) : ∃ j < a, ∀ x : Cl K, x ^ (p ^ a) = x → si x = x ^ (p ^ j) := by
  haveI := fixF_finite (K := K) (p := p) ha
  have hk : ∀ x : Cl K, x ^ (p ^ a) = x → x ∈ kSet (K := K) p := fun x hx => ⟨a, ha, hx⟩
  have hinj : ∀ x ∈ kSet (K := K) p, ∀ y ∈ kSet (K := K) p, si x = si y → x = y := by
    intro x hx y hy hxy
    rw [← (h.2.2.1 x hx).2, ← (h.2.2.1 y hy).2, hxy]
  have hT : ∀ x : Cl K, x ^ (p ^ a) = x → si x ^ (p ^ a) = si x := by
    intro x hx
    rw [← autK_map_pow h (hk x hx), hx]
  have hT' : ∀ x : Cl K, x ^ (p ^ a) = x → si' x ^ (p ^ a) = si' x := by
    intro x hx
    have hx' := h.2.1 (hk x hx)
    apply hinj _ (pow_of_mem_kSet p hx' _) _ hx'
    rw [autK_map_pow h hx', (h.2.2.1 x (hk x hx)).1, hx]
  let e : fixF K p a ≃+* fixF K p a :=
    { toFun := fun x => ⟨si x, mem_fixF.2 (hT x (mem_fixF.1 x.2))⟩
      invFun := fun x => ⟨si' x, mem_fixF.2 (hT' x (mem_fixF.1 x.2))⟩
      left_inv := fun x => Subtype.ext (h.2.2.1 x (hk x (mem_fixF.1 x.2))).2
      right_inv := fun x => Subtype.ext (h.2.2.1 x (hk x (mem_fixF.1 x.2))).1
      map_mul' := fun x y => Subtype.ext (h.2.2.2.2 x (hk x (mem_fixF.1 x.2)) y
        (hk y (mem_fixF.1 y.2))).2
      map_add' := fun x y => Subtype.ext (h.2.2.2.2 x (hk x (mem_fixF.1 x.2)) y
        (hk y (mem_fixF.1 y.2))).1 }
  letI : Algebra (ZMod p) (fixF K p a) := ZMod.algebra _ p
  let σ : fixF K p a ≃ₐ[ZMod p] fixF K p a := AlgEquiv.ofRingEquiv (f := e) (fun x => by
    have := RingHom.ext_zmod ((e : fixF K p a →+* fixF K p a).comp (algebraMap (ZMod p) _))
      (algebraMap (ZMod p) (fixF K p a))
    exact congrArg (fun f => f x) this)
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p)
    (fixF K p a)).2 σ
  refine ⟨n % a, Nat.mod_lt _ ha, fun x hx => ?_⟩
  have h1 : σ ⟨x, mem_fixF.2 hx⟩ = ⟨si x, mem_fixF.2 (hT x hx)⟩ := rfl
  rw [← hn, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card] at h1
  have h2 : x ^ (p ^ (n : ℕ)) = si x := by
    have := congrArg Subtype.val h1
    simpa using this
  rw [← h2, pow_mod_exp hx]

end TwistFrobeniusPower
end G
end PadicSections
