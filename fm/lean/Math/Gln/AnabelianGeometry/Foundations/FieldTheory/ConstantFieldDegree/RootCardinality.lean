import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusFixedRootsCard

open Polynomial Classical

variable {F : Type} [Field F] {p : ℕ}

def frobeniusPowFixedRoots₂ (F : Type) [Field F] (p n : ℕ) : Finset F := ((X : F[X]) ^ (p ^ n) - X).roots.toFinset

theorem mem_frobeniusPowFixedRoots_iff (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (c : F) : c ∈ frobeniusPowFixedRoots₂ F p n ↔ c ^ (p ^ n) = c := by
  have h0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F (p := p) (n := n) (by omega) hp.one_lt
  unfold frobeniusPowFixedRoots₂
  rw [Multiset.mem_toFinset, mem_roots h0]
  simp [sub_eq_zero]

theorem card_le (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) : (frobeniusPowFixedRoots₂ F p n).card ≤ p ^ n := by
  unfold frobeniusPowFixedRoots₂
  calc _ ≤ Multiset.card ((X : F[X]) ^ (p ^ n) - X).roots := Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' _
    _ = p ^ n := FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (by omega) hp.one_lt

theorem card_eq [IsAlgClosed F] [CharP F p] (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (frobeniusPowFixedRoots₂ F p n).card = p ^ n := by
  unfold frobeniusPowFixedRoots₂
  have hs : Separable ((X : F[X]) ^ (p ^ n) - X) :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (by omega) hp.one_lt

end FrobeniusFixedRootsCard
end G
end PadicSections

end
