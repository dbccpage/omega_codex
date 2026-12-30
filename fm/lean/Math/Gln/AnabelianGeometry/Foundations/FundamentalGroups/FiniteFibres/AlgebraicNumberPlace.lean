import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

theorem existsValuationSubringOverPrime_holds : ExistsValuationSubringOverPrime := by
  intro p hp
  let A : Subring (AlgebraicClosure ℚ) := (Int.castRingHom (AlgebraicClosure ℚ)).range
  let pa : A := ⟨(p : AlgebraicClosure ℚ), ⟨p, by simp⟩⟩
  have hI : Ideal.span {pa} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp htop
    obtain ⟨n, hn⟩ := b.2
    have h1 := congrArg Subtype.val hb
    simp only [Subring.coe_mul, Subring.coe_one, pa] at h1
    rw [← hn, eq_intCast] at h1
    have h2 : ((p : ℤ) * n : ℤ) = 1 := by exact_mod_cast h1
    have h3 := Int.eq_one_of_mul_eq_one_right (by positivity) h2
    have : p = 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' this
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {pa}) hI
  refine ⟨B, ?_⟩
  have hm := hB ⟨pa, Ideal.subset_span rfl, rfl⟩
  exact (B.mem_nonunits_iff).1 hm

end G
end PadicSections
