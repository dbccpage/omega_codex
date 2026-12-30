import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FactsSiCong

open Polynomial StableImageTrace TeichmullerLiftProperties

theorem sicong_holds : FrobeniusLiftCongruence := by
  intro R _ p q hp hq hc Y si hsy hsc a
  obtain ⟨f, -, rfl⟩ := hq
  set I : Ideal (A0 R Y) := Ideal.span {(p : A0 R Y)}
  suffices h : si a - a ^ (p ^ f) ∈ I by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨b, by rw [← hb, mul_comm]⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  by_cases hnt : Nontrivial (A0 R Y ⧸ I)
  · have hp0 : ((p : ℕ) : A0 R Y ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (A0 R Y ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    have key : (Ideal.Quotient.mk I).comp si =
        (iterateFrobenius (A0 R Y ⧸ I) p f).comp (Ideal.Quotient.mk I) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (X * ∏ a ∈ Y, (X - C a) : R[X]))
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, hsc, iterateFrobenius_def]
        rw [← map_pow, ← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨b, hb⟩ := hc r
        rw [← C_pow, ← C_sub, hb, C_mul, map_mul]
        apply Ideal.mul_mem_right
        rw [map_natCast C, map_natCast]
        exact Ideal.mem_span_singleton_self _
      · simp only [RingHom.comp_apply, iterateFrobenius_def]
        rw [hsy, map_pow]
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, iterateFrobenius_def] at this
    rw [map_sub, this, map_pow, sub_self]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

end FactsSiCong
end G
end PadicSections
