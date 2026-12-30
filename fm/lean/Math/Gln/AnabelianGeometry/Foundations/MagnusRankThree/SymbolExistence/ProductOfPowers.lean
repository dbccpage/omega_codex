import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.BinomialLemmas
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration
namespace PowerProductValues

variable {p : ℕ} [Fact p.Prime]

theorem pow_mod_of {A : Type} [CommRing A] (x : A) {k : ℕ} (hk : x ^ k = 1) (n : ℕ) :
    x ^ (n % k) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, hk, one_pow, one_mul]

theorem pow_val {A : Type} [CommRing A] (hp3 : 3 ≤ p) {w m N : ℕ} (hw : 1 ≤ w) (hwm : w ≤ m)
    (hN : (p : A) ^ N = 0) (hN1 : N ≤ m + w) (hN2 : N ≤ 2 * m) (Y : A) (y : ℤ_[p]) :
    (1 + (p : A) ^ w * Y) ^ (PadicInt.toZModPow N ((p : ℤ_[p]) ^ (m - w) * y)).val =
      1 + (p : A) ^ m * (((PadicInt.toZModPow N y).val : ℕ) * Y) := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have e : PadicInt.toZModPow N ((p : ℤ_[p]) ^ (m - w) * y) =
      ((p ^ (m - w) * (PadicInt.toZModPow N y).val : ℕ) : ZMod (p ^ N)) := by
    rw [map_mul, map_pow, map_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast, pow_mod_of _ (SquareZeroPowers.pow_one_eq Fact.out hp3 hw hN Y),
    SquareZeroPowers.pow_lin Fact.out hp3 hw hwm hN hN1 hN2]
  ring

theorem prod_val {A : Type} [CommRing A] (hp3 : 3 ≤ p) {g w m N : ℕ} (hw : 1 ≤ w) (hwm : w ≤ m)
    (hN : (p : A) ^ N = 0) (hN1 : N ≤ m + w) (hN2 : N ≤ 2 * m) (Y : SL g → A)
    (v : SL g → ℤ_[p]) (hv : ∀ i, ∃ y : ℤ_[p], v i = (p : ℤ_[p]) ^ (m - w) * y) :
    ∃ q : SL g → ℕ, ∏ i, (1 + (p : A) ^ w * Y i) ^ (PadicInt.toZModPow N (v i)).val =
      1 + (p : A) ^ m * ∑ i, ((q i : ℕ) : A) * Y i := by
  choose y hy using hv
  refine ⟨fun i => (PadicInt.toZModPow N (y i)).val, ?_⟩
  have h2 : (p : A) ^ m * (p : A) ^ m = 0 := by
    rw [← pow_add]; exact SquareZeroPowers.pow_zero_of hN _ (by omega)
  rw [← SquareZeroPowers.prod_lin _ _ h2]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hy i, pow_val hp3 hw hwm hN hN1 hN2]

end PowerProductValues
end MagnusRankThree
end PadicSections
