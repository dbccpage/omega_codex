import Gln.ForMathlib.Elimination.Root.Derivative

open MvPolynomial Set

namespace Size

variable {R : Type*} [CommRing R] {K : Type*} [Field K] {ι κ τ : Type*} [Fintype κ]
variable {σ : GrowthScale} {s g : ℕ}

theorem hasSmallRelation_of_mem_smallRoots [IsDomain R] {S : Set R} {A : Type*} [CommRing A]
    [Algebra A R] {x : κ → R} [Finite τ] (hS : S ⊆ range (algebraMap A R))
    (hx : AlgebraicIndependent A x) (card : Fintype.card κ ≤ σ.dim s) {t : τ → R}
    (ht : ∀ i, t i ∈ smallRoots (σ s) (S ∪ range x)) (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ (s + 10)) S t :=
  hasSmallRelation_of_not_algebraicIndependent hS hx (fun j ↦ mem_smallRoots_of_mem (by simp))
    (fun _ ↦ hasSmallRelation_option card) ht dependent

variable {S : Set K} {a : K}

theorem mem_smallRoots_of_isAlgebraic_adjoin {k ν : Type*} [Field k] [Algebra k K] [Finite ν]
    (hS : S ⊆ range (algebraMap k K)) {x : κ → K} (hx : AlgebraicIndependent k x) {y : ν → K}
    (card : Fintype.card κ ≤ σ.dim s) (hy : ∀ i, y i ∈ smallRoots (σ s) (S ∪ range x))
    (ha : a ∈ smallRoots (σ s) (S ∪ range x))
    (alg : IsAlgebraic (IntermediateField.adjoin k (range y)) a) :
    a ∈ smallRoots (σ (s + 10)) (S ∪ range y) := by
  obtain ⟨J, free, algebraic⟩ := exists_algebraicIndependent_restrict k y
  have over_J : IsAlgebraic (Algebra.adjoin k (range fun j : J ↦ y j)) a :=
    (IntermediateField.isAlgebraic_adjoin_iff.1 alg).adjoin_of_forall_isAlgebraic
      fun x hx ↦ forall_mem_range.2 algebraic x hx.1
  have related : HasSmallRelation (σ (s + 10)) S (Option.elim · a fun j : J ↦ y j) :=
    hasSmallRelation_of_mem_smallRoots hS hx card (Option.rec ha (hy ·))
      fun independent ↦ (AlgebraicIndependent.option_iff.1 independent).2 over_J
  have root : a ∈ smallRoots (σ (s + 10)) (S ∪ range fun j : J ↦ y j) :=
    related.or_mem_smallRoots_of_optionElim.resolve_left (·.not_algebraicIndependent hS free)
  exact smallRoots_mono le_rfl (union_subset_union_right S (range_comp_subset_range _ y)) root

theorem exists_le_two_pow_isIntegral_natCast_mul (ha : a ∈ smallRoots g ∅) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ g ∧ IsIntegral ℤ (N * a) := by
  obtain ⟨Q, small, ne, root⟩ :=
    exists_isRoot_map_of_mem_smallRoots (S := ∅) (algebraMap ℤ K) (by simpa)
  have le : Q.leadingCoeff.natAbs ≤ 2 ^ g := by
    simpa [mem_smallPolyValues_empty] using polynomial_coeff_mem_smallPolyValues small Q.natDegree
  have integral : IsIntegral ℤ (Q.leadingCoeff.sign • Q.leadingCoeff • a) :=
    (isIntegral_leadingCoeff_smul Q a ((Q.eval_map_algebraMap a).symm.trans root)).smul _
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, natCast_zsmul, nsmul_eq_mul] at integral
  exact ⟨_, by simpa, le, integral⟩

theorem den_le_of_mem_smallRoots {q : ℚ} (hq : q ∈ smallRoots g ∅) : q.den ≤ 2 ^ g := by
  obtain ⟨N, pos, le, integral⟩ := exists_le_two_pow_isIntegral_natCast_mul hq
  obtain ⟨m, (eq : (m : ℚ) = N * q)⟩ := IsIntegrallyClosed.isIntegral_iff.1 integral
  have dvd : q.den ∣ N := by
    simpa [Rat.divInt_eq_div, eq, pos.ne', Int.natCast_dvd_natCast] using Rat.den_dvd m N
  exact (Nat.le_of_dvd pos dvd).trans le

theorem natAbs_num_le_of_mem_smallRoots {q : ℚ} (hq : q ∈ smallRoots (σ s) ∅) :
    q.num.natAbs ≤ 2 ^ σ (s + 2) := by
  obtain rfl | ne_zero := eq_or_ne q 0
  · simp
  · rw [← Rat.den_inv_of_ne_zero ne_zero]
    exact den_le_of_mem_smallRoots (inv_mem_smallRoots hq)

theorem exists_common_den_le_of_mem_smallRoots (hσ : σ.Absorbs id) {x : κ → ℚ}
    (card : Fintype.card κ ≤ σ s) (small : ∀ i, x i ∈ smallRoots (σ s) ∅) :
    ∃ (N : ℕ) (a : κ → ℤ), 0 < N ∧ N ≤ σ (s + 3) ∧ (↑) ∘ a = N • x ∧
      ∀ i, (a i).natAbs ≤ σ (s + 5) := by
  let N := ∏ i, (x i).den
  have pos : 0 < N := Finset.prod_pos fun i _ ↦ (x i).den_pos
  choose c eq using fun i ↦ Finset.dvd_prod_of_mem (x · |>.den) (Finset.mem_univ i)
  have den_le (i) : (x i).den ≤ σ (s + 2) :=
    hσ.le_of_le_two_pow (den_le_of_mem_smallRoots (small i))
  have num_le (i) : (x i).num.natAbs ≤ σ (s + 4) :=
    hσ.le_of_le_two_pow (natAbs_num_le_of_mem_smallRoots (small i))
  have N_le : N ≤ σ (s + 3) :=
    σ.prod_le (σ.le_dim_of_level_le (hσ.le_dim_succ_of_le_size card) (by omega)) fun i _ ↦ den_le i
  have c_le (i) : c i ≤ σ (s + 4) :=
    σ.le_size_of_level_le ((Nat.le_of_dvd pos (Dvd.intro_left _ (eq i).symm)).trans N_le) (by omega)
  refine ⟨N, fun i ↦ c i * (x i).num, pos, N_le, funext fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [N, eq i, ← Rat.mul_den_eq_num, mul_assoc, mul_comm]
  · simpa [Int.natAbs_mul] using σ.mul_le (c_le i) (num_le i)

end Size
