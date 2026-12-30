import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement

namespace AbsoluteGrothendieck.ThricePuncturedLine
open NumberField Module

theorem regular_of_minkowski_bound (l : ℕ) [hl : Fact l.Prime] (h2 : 2 < l)
    (hb : ((l ^ (l - 2)) ^ l : ℝ) * ((4 / 3.14) ^ ((l - 1) * l) * (((l - 1) * l).factorial : ℝ) ^ 2) <
      (((l - 1) * l : ℕ) : ℝ) ^ (2 * ((l - 1) * l))) : Reg l := by
  intro K L _ _ _ _ _ _ _ hd
  by_contra hn
  have hu : ∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), Algebra.IsUnramifiedAt (𝓞 K) P := by
    intro P hP
    by_contra h
    exact hn ⟨P, hP, h⟩
  have hD : differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
    exact (dvd_differentIdeal_iff.1 (Ideal.dvd_iff_le.2 hle)) (hu P hP)
  have h1 := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have h3 : discr K = (-1) ^ ((l - 1) / 2) * l ^ (l - 2) := IsCyclotomicExtension.Rat.discr_prime l K
  rw [hD, Ideal.absNorm_top, one_mul, hd, h3] at h1
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast] at h1
  have : NeZero l := ⟨hl.out.ne_zero⟩
  have hK : finrank ℚ K = l - 1 := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hl.out.pos),
      Nat.totient_prime hl.out]
  have hL : finrank ℚ L = (l - 1) * l := by
    rw [← finrank_mul_finrank ℚ K L, hK, hd]
  have : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K h2
  have : IsTotallyComplex L := isTotallyComplex_of_algebra K L
  have h4 := abs_discr_ge_of_isTotallyComplex L
  have h5 : ((|discr L| : ℤ) : ℝ) = (l ^ (l - 2)) ^ l := by
    rw [← Int.natCast_natAbs, h1]
    push_cast
    rfl
  rw [hL, h5, div_le_iff₀ (by positivity)] at h4
  have h6 : 4 / Real.pi ≤ 4 / 3.14 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le
  refine absurd (h4.trans ?_) (not_le.2 hb)
  gcongr

theorem tameInertia_reg : RegularityStatement := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨regular_of_minkowski_bound 3 (by norm_num) ?_, regular_of_minkowski_bound 5 (by norm_num) ?_, regular_of_minkowski_bound 7 (by norm_num) ?_⟩ <;>
    norm_num [Nat.factorial]

end AbsoluteGrothendieck.ThricePuncturedLine
