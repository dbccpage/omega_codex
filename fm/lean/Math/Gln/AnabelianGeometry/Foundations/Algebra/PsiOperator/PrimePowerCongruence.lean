import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace SubPowIdealMem

theorem sub_pow_mem {R : Type} [CommRing R] {p : ℕ} (I : Ideal R) (hp : (p : R) ∈ I)
    {a b : R} (h : a - b ∈ I) (k : ℕ) : a ^ p ^ k - b ^ p ^ k ∈ I ^ (k + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hg : (∑ i ∈ Finset.range p, (a ^ p ^ k) ^ i * (b ^ p ^ k) ^ (p - 1 - i)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_geom_sum₂, map_pow, map_pow]
      have hab : (Ideal.Quotient.mk I) a = (Ideal.Quotient.mk I) b := by
        rw [← sub_eq_zero, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
      rw [hab, geom_sum₂_self]
      have : (Ideal.Quotient.mk I) (p : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hp
      rw [map_natCast] at this
      rw [this, zero_mul]
    rw [pow_succ p k, pow_mul, pow_mul, ← geom_sum₂_mul]
    have := Ideal.mul_mem_mul hg ih
    rwa [← pow_succ'] at this

end SubPowIdealMem
end Hzk
end G
end PadicSections
