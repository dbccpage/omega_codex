import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

namespace PadicSections
namespace G
namespace Hzk

theorem mk_pow_eq_zero_truncatedWitt (W : Type) [CommRing W] (p : W) (κ : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : TruncatedWittModel.PowerQuotientRing W p κ) ^ κ = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem mem_span_of_pow_mul_eq_zero_truncatedWitt (W : Type) [CommRing W] [IsDomain W] (p : W) (hp : p ≠ 0) (κ e : ℕ)
    (he : e < κ) (b : TruncatedWittModel.PowerQuotientRing W p κ)
    (hb : (Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : TruncatedWittModel.PowerQuotientRing W p κ) ^ e * b = 0) :
    b ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : TruncatedWittModel.PowerQuotientRing W p κ)} := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
  have hk : κ = e + (κ - e - 1) + 1 := by omega
  have h2 : p ^ e * w = p ^ e * (c * p ^ (κ - e - 1) * p) := by
    rw [← hc]
    conv_lhs => rw [hk]
    ring
  have hw : w = c * p ^ (κ - e - 1) * p := mul_left_cancel₀ (pow_ne_zero e hp) h2
  rw [hw, map_mul]
  exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩

end Hzk
end G
end PadicSections
