import Mathlib

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial
open scoped Classical

theorem card_pow_eq_self_eq_card_roots {F : Type} [Field F] (q : ℕ) (hq : 1 < q) :
    Nat.card {c : F // c ^ q = c} = ((X ^ q - X : F[X]).roots.toFinset).card := by
  classical
  have hP : (X ^ q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  simp [Multiset.mem_toFinset, mem_roots hP, sub_eq_zero]

theorem card_pow_eq_self_le {F : Type} [Field F] (q : ℕ) (hq : 1 < q) :
    Nat.card {c : F // c ^ q = c} ≤ q := by
  rw [card_pow_eq_self_eq_card_roots q hq]
  calc _ ≤ Multiset.card (X ^ q - X : F[X]).roots := Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' _
    _ = q := FiniteField.X_pow_card_sub_X_natDegree_eq F hq

theorem card_pow_eq_self_of_isAlgClosed {E : Type} [Field E] [IsAlgClosed E] (p : ℕ)
    [hp : Fact p.Prime] [CharP E p] (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {x : E // x ^ (p ^ n) = x} = p ^ n := by
  have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.out.one_lt
  rw [card_pow_eq_self_eq_card_roots _ h1]
  have hsep : (X ^ (p ^ n) - X : E[X]).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    FiniteField.X_pow_card_sub_X_natDegree_eq E h1]

end KummerReductionSourceData
end G
end PadicSections
