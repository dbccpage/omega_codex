import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial

theorem ScaledMinpoly.exists_common_denominator_range {R F : Type} [CommRing R] [Field F] (ι : R →+* F) (fr : ∀ z : F, ∃ a b : R, z = ι a / ι b) (c : ℕ → F) (n : ℕ) :
    ∃ d : R, ι d ≠ 0 ∧ ∀ i < n, c i * ι d ∈ ι.range := by
  induction n with
  | zero => exact ⟨1, by simp, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨d, d0, hd⟩ := ih
    obtain ⟨a, b, e⟩ := fr (c n)
    by_cases b0 : ι b = 0
    · refine ⟨d, d0, fun i h => (Nat.lt_succ_iff_lt_or_eq.1 h).elim (hd i) fun q => ?_⟩
      rw [q, e, b0, div_zero, zero_mul]
      exact zero_mem _
    · refine ⟨d * b, by rw [map_mul]; exact mul_ne_zero d0 b0, fun i h => ?_⟩
      rw [map_mul]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with q | q
      · rw [← mul_assoc]
        exact mul_mem (hd i q) ⟨b, rfl⟩
      · rw [q, e, mul_comm (ι d), ← mul_assoc, div_mul_cancel₀ _ b0]
        exact mul_mem ⟨a, rfl⟩ ⟨d, rfl⟩

theorem monicLiftOfScaledMinpoly_of_separableIff (sep : HilbertianFields.GenericallySeparableIffSeparable) : HilbertianFields.MonicLiftOfScaledMinpoly := by
  intro R F Ω _ _ _ _ ι x inj fr sx
  obtain ⟨d, d0, hd⟩ := ScaledMinpoly.exists_common_denominator_range ι fr (minpoly F x).coeff (minpoly F x).natDegree
  have mo := minpoly.monic sx.isIntegral
  have e : minpoly F (algebraMap F Ω (ι d) * x) = (minpoly F x).scaleRoots (ι d) := by
    rw [← Algebra.smul_def]
    exact IsIntegrallyClosed.minpoly_smul d0 sx.isIntegral
  have li : (minpoly F x).scaleRoots (ι d) ∈ lifts ι := (lifts_iff_coeff_lifts _).2 fun i => by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i (minpoly F x).natDegree with q | q | q
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt q)
      rw [hk, pow_succ', ← mul_assoc]
      exact ι.range.mul_mem (hd i q) (ι.range.pow_mem (ι.mem_range_self d) k)
    · rw [q, mo.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one ι⟩
    · rw [coeff_eq_zero_of_natDegree_lt q, zero_mul]
      exact ⟨0, map_zero ι⟩
  obtain ⟨h, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic li ((monic_scaleRoots_iff _).2 mo)
  refine ⟨h, d, fun z => d0 (by rw [z, map_zero]), h2, (sep R F ι h inj).2 ?_, h1.trans e.symm⟩
  rw [h1, ← e]
  exact mem_separableClosure_iff.1 (mul_mem ((separableClosure F Ω).algebraMap_mem _) (mem_separableClosure_iff.2 sx))

end HilbertianFields.HilbertianProofs
