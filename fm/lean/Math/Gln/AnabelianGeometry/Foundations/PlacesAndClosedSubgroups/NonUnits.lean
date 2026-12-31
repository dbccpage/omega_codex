import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.Statement
import Mathlib

namespace PadicSections
namespace G
namespace HR

private theorem not_isUnit_prime_rangeRestrict_intCast (p : ℕ) (hp : p.Prime) :
    ¬ IsUnit ((Int.castRingHom Qb).rangeRestrict (p : ℤ)) := by
  intro h
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨n, hn⟩ := y.2
  have h1 : ((p : ℤ) * n : ℤ) = (1 : ℤ) := by
    have := congrArg Subtype.val hy
    simp only [Subring.coe_mul, RingHom.coe_rangeRestrict, OneMemClass.coe_one] at this
    rw [← hn] at this
    simp only [eq_intCast] at this
    exact_mod_cast this
  have h2 := Int.eq_one_or_neg_one_of_mul_eq_one h1
  rcases h2 with h2 | h2
  · exact hp.one_lt.ne' (by exact_mod_cast h2)
  · omega

theorem existsQbarValuationSubringOverPrime_holds : ExistsQbarValuationSubringOverPrime := by
  intro p hp
  let A : Subring Qb := (Int.castRingHom Qb).range
  let xp : A := (Int.castRingHom Qb).rangeRestrict (p : ℤ)
  have hI : Ideal.span {xp} ≠ ⊤ := by
    intro h
    exact not_isUnit_prime_rangeRestrict_intCast p hp (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨B, ?_⟩
  have hm : A.subtype xp ∈ B.nonunits := hB ⟨xp, Ideal.subset_span rfl, rfl⟩
  have hv := (B.mem_nonunits_iff).mp hm
  simpa [xp, A] using hv

end HR
end G
end PadicSections
