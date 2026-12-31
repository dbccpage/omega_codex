import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSubfieldLevels

open Polynomial

variable {R : Type} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p]

variable (R p) in
def lev (a : ℕ) : Subfield R := (iterateFrobenius R p a).eqLocusField (RingHom.id R)

theorem mem_lev {a : ℕ} {x : R} : x ∈ lev R p a ↔ x ^ (p ^ a) = x := by
  simp [lev, iterateFrobenius_def]

omit [Fact p.Prime] [CharP R p] in
theorem pow_mod_lev {a : ℕ} {x : R} (hx : x ^ (p ^ a) = x) (u : ℕ) :
    x ^ (p ^ u) = x ^ (p ^ (u % a)) := by
  have key : ∀ q : ℕ, x ^ (p ^ (a * q)) = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  conv_lhs => rw [← Nat.div_add_mod u a, pow_add, pow_mul, key]

theorem card_lev [IsAlgClosed R] {a : ℕ} (ha : a ≠ 0) : Nat.card (lev R p a) = p ^ a := by
  classical
  have hp : p.Prime := Fact.out
  set P : R[X] := X ^ p ^ a - X with hP
  have hsep : P.Separable := galois_poly_separable p (p ^ a) (dvd_pow_self p ha)
  have hspl : (P.map (algebraMap R R)).Splits := IsAlgClosed.splits _
  have hc := card_rootSet_eq_natDegree (F := R) (K := R) hsep hspl
  have hdeg : P.natDegree = p ^ a := FiniteField.X_pow_card_pow_sub_X_natDegree_eq R ha hp.one_lt
  have hne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; exact (pow_pos hp.pos a).ne' hdeg.symm
  have hset : ∀ x : R, x ∈ lev R p a ↔ x ∈ P.rootSet R := by
    intro x
    rw [mem_lev, mem_rootSet]
    refine ⟨fun h => ⟨hne, by simp [hP, h]⟩, fun h => ?_⟩
    have h2 := h.2
    simpa [hP, sub_eq_zero] using h2
  rw [← hdeg, ← hc, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight hset)

instance finite_lev [IsAlgClosed R] (a : ℕ) [NeZero a] : Finite (lev R p a) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_lev (NeZero.ne a)]; exact (pow_pos (Fact.out : p.Prime).pos a).ne')

end FiniteSubfieldLevels
end G
end PadicSections

namespace PadicSections
namespace G
namespace FiniteSubfieldLevels

variable {R : Type} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p] [IsAlgClosed R]

theorem finrank_lev (a : ℕ) [NeZero a] [Algebra (ZMod p) (lev R p a)] :
    Module.finrank (ZMod p) (lev R p a) = a := by
  have hp : p.Prime := Fact.out
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := lev R p a)
  rw [card_lev (NeZero.ne a), Nat.card_zmod] at h1
  exact (Nat.pow_right_injective hp.two_le h1).symm

theorem frob_exists (a : ℕ) [NeZero a] (τ : lev R p a ≃+* lev R p a) :
    ∃ n < a, ∀ y : lev R p a, ((τ y : lev R p a) : R) = (y : R) ^ (p ^ n) := by
  haveI : CharP (lev R p a) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff R p n]
    exact ⟨fun h => by simpa using congrArg Subtype.val h, fun h => Subtype.ext (by simpa using h)⟩⟩
  letI : Algebra (ZMod p) (lev R p a) := ZMod.algebra (lev R p a) p
  haveI : Fintype (lev R p a) := Fintype.ofFinite _
  let τa : lev R p a ≃ₐ[ZMod p] lev R p a := AlgEquiv.ofRingEquiv (f := τ) (fun x => by
    rw [← ZMod.natCast_zmod_val x]
    simp only [map_natCast])
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (lev R p a)).2 τa
  refine ⟨n.1, lt_of_lt_of_eq n.2 (finrank_lev (R := R) (p := p) a), fun y => ?_⟩
  have h2 := congrArg (fun e : lev R p a ≃ₐ[ZMod p] lev R p a => ((e y : lev R p a) : R)) hn
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h2
  rw [show τ y = τa y from rfl, ← h2]
  simp

theorem frob_uniq (a : ℕ) [NeZero a] {u v : ℕ}
    (h : ∀ y : R, y ^ (p ^ a) = y → y ^ (p ^ u) = y ^ (p ^ v)) : u % a = v % a := by
  haveI : CharP (lev R p a) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff R p n]
    exact ⟨fun h => by simpa using congrArg Subtype.val h, fun h => Subtype.ext (by simpa using h)⟩⟩
  letI : Algebra (ZMod p) (lev R p a) := ZMod.algebra (lev R p a) p
  haveI : Fintype (lev R p a) := Fintype.ofFinite _
  have ho : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (lev R p a)) = a := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, finrank_lev (R := R) (p := p) a]
  have he : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (lev R p a) ^ u =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (lev R p a) ^ v := by
    ext y
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    push_cast
    exact h y (mem_lev.1 y.2)
  rw [← ho]
  exact pow_inj_mod.1 he

theorem lev_dvd (a : ℕ) [NeZero a] {k : ℤ} (h : ∀ y : R, y ^ (p ^ a) = y → y ≠ 0 → y ^ k = 1) :
    ((p ^ a - 1 : ℕ) : ℤ) ∣ k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (lev R p a)ˣ)
  have hord : orderOf g = p ^ a - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, card_lev (NeZero.ne a)]
  rw [← hord]
  apply orderOf_dvd_iff_zpow_eq_one.2
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val, Units.val_one]
  apply Subtype.ext
  have h0 : ((g : lev R p a) : R) ≠ 0 := fun h0 => g.ne_zero (Subtype.ext h0)
  have h1 := h ((g : lev R p a) : R) (mem_lev.1 (g : lev R p a).2) h0
  have h3 := map_zpow₀ (lev R p a).subtype (g : lev R p a) k
  simp only [Subfield.coe_subtype] at h3
  rw [h3, h1]
  rfl

end FiniteSubfieldLevels
end G
end PadicSections
