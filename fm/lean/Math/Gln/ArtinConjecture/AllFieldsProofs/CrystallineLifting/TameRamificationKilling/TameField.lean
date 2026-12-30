import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.WildInertia
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
open scoped IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]


theorem map_mem_adjoin (s : Gal((PadicAlgCl p)/ℚ_[p])) (S : Set (PadicAlgCl p)) (hS : ∀ a ∈ S, s a ∈ IntermediateField.adjoin ℚ_[p] S)
    {y : (PadicAlgCl p)} (hy : y ∈ IntermediateField.adjoin ℚ_[p] S) : s y ∈ IntermediateField.adjoin ℚ_[p] S := by
  have h : s y ∈ (IntermediateField.adjoin ℚ_[p] S).map (s : (PadicAlgCl p) →ₐ[ℚ_[p]] (PadicAlgCl p)) := ⟨y, hy, rfl⟩
  rw [IntermediateField.adjoin_map] at h
  refine (IntermediateField.adjoin_le_iff.2 ?_) h
  rintro _ ⟨a, ha, rfl⟩
  exact hS a ha

theorem fix_adjoin (s : Gal((PadicAlgCl p)/ℚ_[p])) (S : Set (PadicAlgCl p)) (hS : ∀ a ∈ S, s a = a)
    {y : (PadicAlgCl p)} (hy : y ∈ IntermediateField.adjoin ℚ_[p] S) : s y = y := by
  have hle : IntermediateField.adjoin ℚ_[p] S ≤ IntermediateField.fixedField (Subgroup.zpowers s) := by
    refine IntermediateField.adjoin_le_iff.2 fun a ha => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => ?_
    have h1 : Subgroup.zpowers s ≤ MulAction.stabilizer Gal((PadicAlgCl p)/ℚ_[p]) a :=
      (Subgroup.zpowers_le (H := MulAction.stabilizer Gal((PadicAlgCl p)/ℚ_[p]) a)).2
        (MulAction.mem_stabilizer_iff.2 (hS a ha))
    exact MulAction.mem_stabilizer_iff.1 (h1 hg)
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) s (Subgroup.mem_zpowers s)

theorem root_far {η : (PadicAlgCl p)} {N : ℕ} (hη : η ^ N = 1) (h1 : η ≠ 1) (hN : p.Coprime N) : 1 ≤ ‖η - 1‖ := by
  by_contra hcon
  push Not at hcon
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact (Nat.Prime.one_lt hp.out).ne' (Nat.coprime_zero_right p |>.1 hN)
  have hη1 : ‖η‖ = 1 := by
    have := congrArg norm hη
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).1 this
  have hsum : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have hsplit : ∑ i ∈ Finset.range N, η ^ i = (N : (PadicAlgCl p)) + ∑ i ∈ Finset.range N, (η ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hsmall : ‖∑ i ∈ Finset.range N, (η ^ i - 1)‖ < 1 := by
    apply norm_sum_lt _ _ one_pos
    intro i _
    have h2 : η ^ i - 1 = (∑ j ∈ Finset.range i, η ^ j) * (η - 1) := (geom_sum_mul η i).symm
    rw [h2, norm_mul]
    have h3 : ‖∑ j ∈ Finset.range i, η ^ j‖ ≤ 1 :=
      norm_sum_le _ _ zero_le_one fun j _ => by rw [norm_pow, hη1, one_pow]
    calc ‖∑ j ∈ Finset.range i, η ^ j‖ * ‖η - 1‖ ≤ 1 * ‖η - 1‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact hcon
  have hNn : ‖(N : (PadicAlgCl p))‖ = 1 := norm_natCast_eq_one hN
  have h4 : ‖(N : (PadicAlgCl p)) + ∑ i ∈ Finset.range N, (η ^ i - 1)‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hNn]; exact hsmall.ne'), hNn]
    exact max_eq_left hsmall.le
  rw [← hsplit, hsum, norm_zero] at h4
  exact zero_ne_one h4

theorem hasDeg0_mul {s t : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) (ht : HasDeg t 0) : HasDeg (s * t) 0 := by
  intro x hx
  have h1 := hs (t x) (by rw [norm_gal]; exact hx)
  have h2 := ht x hx
  simp only [pow_zero, pow_one] at h1 h2 ⊢
  have h3 : (s * t) x - x = (s (t x) - t x) + (t x - x) := by rw [AlgEquiv.mul_apply]; ring
  rw [h3]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

theorem hasDeg0_pow {s : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) (n : ℕ) : HasDeg (s ^ n) 0 := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih => rw [pow_succ]; exact hasDeg0_mul ih hs

theorem not_dvd_pow_sub_one {a : ℤ_[p]} {e : ℕ} (h1 : (p : ℤ_[p]) ∣ a - 1) (h2 : ¬ (p : ℤ_[p]) ^ 2 ∣ a - 1)
    (he : p.Coprime e) : ¬ (p : ℤ_[p]) ^ 2 ∣ a ^ e - 1 := by
  set S := ∑ i ∈ Finset.range e, a ^ i with hS
  have hprod : a ^ e - 1 = (a - 1) * S := by rw [hS, mul_comm]; exact (geom_sum_mul a e).symm
  have hSe : (p : ℤ_[p]) ∣ S - e := by
    have : S - e = ∑ i ∈ Finset.range e, (a ^ i - 1) := by rw [hS, Finset.sum_sub_distrib]; simp
    rw [this]
    exact Finset.dvd_sum fun i _ => (h1.trans (by simpa using sub_dvd_pow_sub_pow a 1 i))
  have hen : ‖(e : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def]; push_cast
    exact Padic.norm_natCast_eq_one_iff.2 he
  have hSu : IsUnit S := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one S) ?_
    by_contra hlt
    push Not at hlt
    have hpS : (p : ℤ_[p]) ∣ S := (PadicInt.norm_lt_one_iff_dvd S).1 hlt
    have hpe : (p : ℤ_[p]) ∣ (e : ℤ_[p]) := by
      have := dvd_sub hpS hSe
      simpa using this
    have := (PadicInt.norm_lt_one_iff_dvd _).2 hpe
    rw [hen] at this
    exact lt_irrefl _ this
  rw [hprod]
  intro h
  exact h2 ((IsUnit.dvd_mul_right hSu).1 h)

end ArtinAllFieldsProofs.TameRamificationKillingField
