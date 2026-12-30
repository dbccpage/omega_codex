import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.FrobeniusFixedCard

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem dvd_of_card_pow_fixed_eq {k3 : Type} [Field k3] [Finite k3] (p : ℕ) [hp : Fact p.Prime]
    [CharP k3 p] (m n : ℕ) (hm : Nat.card k3 = p ^ m)
    (hn : Nat.card {a : k3 // a ^ (p ^ n) = a} = p ^ n) : n ∣ m := by
  let S : Subfield k3 := (iterateFrobenius k3 p n).eqLocusField (RingHom.id k3)
  have hS : Nat.card S = p ^ n := by
    rw [← hn]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
      simp [S, iterateFrobenius_def])
  let _ := Fintype.ofFinite k3
  let _ : Fintype S := Fintype.ofFinite S
  have key := Module.card_eq_pow_finrank (K := S) (V := k3)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hm, hS, ← pow_mul] at key
  exact ⟨_, Nat.pow_right_injective hp.out.two_le key⟩

theorem card_pow_card_fixed_eq_card {k3 F : Type} [Field k3] [Finite k3] [Field F]
    (f : k3 →+* F) : Nat.card {c : F // c ^ Nat.card k3 = c} = Nat.card k3 := by
  let _ := Fintype.ofFinite k3
  have h1 : 1 < Nat.card k3 := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  refine le_antisymm (card_pow_eq_self_le _ h1) ?_
  have : Finite {c : F // c ^ Nat.card k3 = c} := by
    classical
    have hP := FiniteField.X_pow_card_sub_X_ne_zero F h1
    exact Finite.of_injective (fun c : {c : F // c ^ Nat.card k3 = c} =>
      (⟨c.1, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          c.2, sub_self]))⟩ :
        {x // x ∈ (Polynomial.X ^ Nat.card k3 - Polynomial.X : Polynomial F).roots.toFinset}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  exact Nat.card_le_card_of_injective
    (fun a : k3 => (⟨f a, by
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩ :
        {c : F // c ^ Nat.card k3 = c})) (fun a b h => f.injective (congrArg Subtype.val h))

theorem pow_pow_eq_self_of_pow_eq_self₃ {F : Type} [Monoid F] (c : F) (q d : ℕ) (h : c ^ q = c) :
    c ^ (q ^ d) = c := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_mul, ih, h]

end KummerReductionSourceData
end G
end PadicSections
