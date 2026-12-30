import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.PowerCoefficientsVanish

noncomputable section

namespace PadicSections
namespace G
namespace TwistCoefficients
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums PadicSections.G.SeriesFrobeniusShift PadicSections.G.TwistValuationPowers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def gam (d : k) (s n : ℕ) : k := (s.choose n : k) * d ^ (s - n)

def vv (p : ℕ) (d : k) (u : ℕ → F) (n : ℕ) : F :=
  ∑ s ∈ Finset.range p, algebraMap k F (gam d s n) * u s

theorem s1 (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p] (t : F) (c d : k) (hd : d ^ p = c)
    (u : ℕ → F) :
    ∑ s ∈ Finset.range p, u s ^ p * t ^ s = ∑ n ∈ Finset.range p,
      vv p d u n ^ p * (t - algebraMap k F c) ^ n := by
  unfold vv
  have hV : ∀ n, (∑ s ∈ Finset.range p, algebraMap k F (gam d s n) * u s) ^ p =
      ∑ s ∈ Finset.range p, algebraMap k F ((s.choose n : k) * c ^ (s - n)) * u s ^ p := by
    intro n
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← map_pow]
    congr 2
    simp only [gam, mul_pow]
    congr 1
    · rw [← frobenius_def, map_natCast]
    · rw [← pow_mul, mul_comm, pow_mul, hd]
  simp only [hV, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsp := Finset.mem_range.1 hs
  have ht : t ^ s = ((t - algebraMap k F c) + algebraMap k F c) ^ s := by ring_nf
  rw [ht, add_pow, Finset.mul_sum]
  symm
  have hsub : Finset.range (s + 1) ⊆ Finset.range p := fun x hx => Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega)
  refine (Finset.sum_subset hsub (fun n _ hn => ?_)).symm.trans ?_
  · have : s < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul, map_zero, zero_mul, zero_mul]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_natCast, map_pow]; ring

end TwistCoefficients
end G
end PadicSections
