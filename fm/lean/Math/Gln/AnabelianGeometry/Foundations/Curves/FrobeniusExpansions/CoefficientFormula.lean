import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.ChangeOfParameter

noncomputable section

namespace PadicSections
namespace G
namespace TwistSeriesIdentity
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums PadicSections.G.SeriesFrobeniusShift PadicSections.G.TwistValuationPowers PadicSections.G.TwistCoefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem e2 (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p] (t : F) (c d : k)
    (hd : d ^ p = c) (u : ℕ → F) :
    (t - algebraMap k F c) ^ p * ∑ s ∈ Finset.range p, u s ^ p * t ^ s =
      ((t - algebraMap k F c) * vv p d u 0) ^ p + ∑ n ∈ Finset.range (p - 1),
        ((t - algebraMap k F c) * vv p d u (n + 1)) ^ p * (t - algebraMap k F c) ^ (n + 1) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  rw [s1 p t c d hd u, Finset.mul_sum]
  have h := Finset.sum_range_succ'
    (fun n => (t - algebraMap k F c) ^ p * (vv p d u n ^ p * (t - algebraMap k F c) ^ n)) (p - 1)
  rw [Nat.sub_add_cancel hp1] at h
  rw [h, pow_zero, mul_one, ← mul_pow, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow, mul_assoc]

theorem e3 (p : ℕ) [hp : Fact p.Prime] (T : F) (d : k) (u : ℕ → F) (n : ℕ) :
    T * vv p d u (n + 1) =
      ∑ s ∈ Finset.range (p - 1), algebraMap k F (gam d (s + 1) (n + 1)) * (T * u (s + 1)) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have h := Finset.sum_range_succ' (fun s => algebraMap k F (gam d s (n + 1)) * u s) (p - 1)
  rw [Nat.sub_add_cancel hp1] at h
  rw [vv, h, gam, Nat.choose_zero_succ, Nat.cast_zero, zero_mul, map_zero, zero_mul, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm]

theorem e4 (p : ℕ) [hp : Fact p.Prime] {V : HPlace k F} {T : F} (d : k) (u : ℕ → F)
    (ah : ℕ → ℕ → k) (hah : ∀ s < p - 1, IsSer V T (T * u (s + 1)) (ah s)) (n : ℕ) :
    IsSer V T (T * vv p d u (n + 1))
      (fun m => ∑ s ∈ Finset.range (p - 1), gam d (s + 1) (n + 1) * ah s m) := by
  rw [e3 p T d u n]
  exact TwistSeriesSums.sum _ _ _ fun s hs => TwistSeriesSums.isSeries_const_mul _ (hah s (Finset.mem_range.1 hs))

theorem e5 (p : ℕ) [hp : Fact p.Prime] (σ : ℕ → ℕ → k) (β : ℕ → ℕ → k) (n m : ℕ) (hn : n < p - 1)
    (hσ : ∀ n' i, σ n' i = if i % p = n' + 1 then β n' (i / p) ^ p else 0) :
    ∑ n' ∈ Finset.range (p - 1), σ n' (p * m + (n + 1)) = β n m ^ p := by
  have hp0 : 0 < p := hp.out.pos
  have hi : (p * m + (n + 1)) % p = n + 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Finset.sum_eq_single n]
  · rw [hσ, if_pos hi, Nat.add_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  · intro n' _ hne
    rw [hσ, if_neg]
    rw [hi]; intro h; exact hne (by omega)
  · intro h; exact absurd (Finset.mem_range.2 hn) h

theorem key (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p] [IsAlgClosed k]
    {V : HPlace k F} {t : F} {c d : k} (hd : d ^ p = c) (hT : IsUnif V (t - algebraMap k F c))
    (u : ℕ → F) (a : ℕ → k)
    (ha : IsSer V (t - algebraMap k F c)
      ((t - algebraMap k F c) ^ p * ∑ s ∈ Finset.range p, u s ^ p * t ^ s) a)
    (ah : ℕ → ℕ → k)
    (hah : ∀ s < p - 1, IsSer V (t - algebraMap k F c) ((t - algebraMap k F c) * u (s + 1)) (ah s))
    (n : ℕ) (hn : n < p - 1) (m : ℕ) :
    a (p * m + (n + 1)) = (∑ s ∈ Finset.range (p - 1), gam d (s + 1) (n + 1) * ah s m) ^ p := by
  have hS : ∀ n ∈ Finset.range (p - 1), IsSer V (t - algebraMap k F c)
      (((t - algebraMap k F c) * vv p d u (n + 1)) ^ p * (t - algebraMap k F c) ^ (n + 1))
      (fun i => if i % p = n + 1 then
        (fun m => ∑ s ∈ Finset.range (p - 1), gam d (s + 1) (n + 1) * ah s m) (i / p) ^ p
        else 0) := by
    intro n hn
    have hn' := Finset.mem_range.1 hn
    exact isSer_pow_char_mul_pow p (β := fun m => ∑ s ∈ Finset.range (p - 1), gam d (s + 1) (n + 1) * ah s m)
      hT.1.le (n + 1) (by omega) (e4 p d u ah hah n)
  have hW := TwistSeriesSums.sum (Finset.range (p - 1)) (V := V) (T := t - algebraMap k F c)
    (fun n => ((t - algebraMap k F c) * vv p d u (n + 1)) ^ p * (t - algebraMap k F c) ^ (n + 1))
    (fun n i => if i % p = n + 1 then
      (∑ s ∈ Finset.range (p - 1), gam d (s + 1) (n + 1) * ah s (i / p)) ^ p else 0)
    hS
  have hy := TwistSeriesSums.sub ha hW
  rw [e2 p t c d hd u, add_sub_cancel_right] at hy
  have hi0 : (p * m + (n + 1)) % p ≠ 0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  have h0 := ppow p hT hy (p * m + (n + 1)) hi0
  rw [sub_eq_zero] at h0
  rw [h0]
  exact e5 p _ (fun n i => ∑ s ∈ Finset.range (p - 1), gam d (s + 1) (n + 1) * ah s i) n m hn
    (fun _ _ => rfl)

end TwistSeriesIdentity
end G
end PadicSections
