import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RootOfUnityNorms

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_primitiveRoot_sub_one_pow₂ {ζ : Qb p} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    ‖ζ - 1‖ ^ (p ^ (k - 1) * (p - 1)) = (p : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h0 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have : NeZero (p ^ (k + 1)) := ⟨h0⟩
  have le : ∀ {a b : Qb p}, IsPrimitiveRoot a (p ^ (k + 1)) → IsPrimitiveRoot b (p ^ (k + 1)) → ‖1 - b‖ ≤ ‖1 - a‖ := by
    intro a b ha hb
    obtain ⟨i, _, hi⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    rw [← hi]
    exact AbsoluteGrothendieck.GaussFields.H1.af1_norm_one_sub_pow_le (AbsoluteGrothendieck.GaussFields.H1.af1_norm_root_one h0 ha.pow_eq_one).le i
  have h1 : ((p : ℕ) : Qb p) = ∏ μ ∈ primitiveRoots (p ^ (k + 1)) (Qb p), (1 - μ) := by
    have := congrArg (Polynomial.eval (1 : Qb p)) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at this
    simpa using this
  have h2 : ‖((p : ℕ) : Qb p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
  rw [← h2, h1, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖1 - ζ‖), Finset.prod_const,
    hζ.card_primitiveRoots, Nat.totient_prime_pow_succ hp.out, norm_sub_rev, Nat.add_sub_cancel]
  intro μ hμ
  have hμ := (mem_primitiveRoots (Nat.pos_of_ne_zero h0)).mp hμ
  exact le_antisymm (le hζ hμ) (le hμ hζ)

theorem norm_aeval_uniformizer_eq_zpow_and_coeff_le {π : Qb p} {e : ℕ} (h : ‖π‖ ^ e = (p : ℝ)⁻¹) (q : ℚ_[p][X]) (hq : q.natDegree < e) :
    (q ≠ 0 → ∃ n : ℤ, ‖aeval π q‖ = ‖π‖ ^ n) ∧ (‖aeval π q‖ ≤ 1 → ∀ i, ‖q.coeff i‖ ≤ 1) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have e0 : e ≠ 0 := by omega
  have r0 : 0 < ‖π‖ := by
    rcases (norm_nonneg π).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow e0] at h
      exact absurd h (by positivity)
  have r1 : ‖π‖ < 1 := by
    by_contra h'
    have := one_le_pow₀ (not_lt.1 h') (n := e)
    rw [h] at this
    exact absurd (inv_lt_one_of_one_lt₀ p1) (not_lt.2 this)
  have cf : ∀ i ∈ q.support, ‖q.coeff i‖ = ‖π‖ ^ (e * (q.coeff i).valuation : ℤ) := by
    intro i hi
    rw [Padic.norm_eq_zpow_neg_valuation (mem_support_iff.1 hi), zpow_mul, zpow_natCast, h, inv_zpow']
  have tm : ∀ i ∈ q.support, ‖algebraMap ℚ_[p] (Qb p) (q.coeff i) * π ^ i‖ = ‖π‖ ^ (e * (q.coeff i).valuation + i : ℤ) := by
    intro i hi
    rw [norm_mul, norm_algebraMap', cf i hi, norm_pow, zpow_add₀ r0.ne', zpow_natCast]
  have lt : ∀ i ∈ q.support, i < e := fun i hi => (le_natDegree_of_mem_supp i hi).trans_lt hq
  by_cases q0 : q = 0
  · subst q0
    simp
  have ne : q.support.Nonempty := support_nonempty.2 q0
  have key : ‖aeval π q‖ = q.support.sup' ne fun i => ‖algebraMap ℚ_[p] (Qb p) (q.coeff i) * π ^ i‖ := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum]
    apply IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne
    intro i hi j hj hij hh
    rw [tm i hi, tm j hj, zpow_right_inj₀ r0 r1.ne] at hh
    have := congrArg (· % (e : ℤ)) hh
    simp only [Int.mul_add_emod_self_left] at this
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt i hi),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt j hj)] at this
    exact hij (by exact_mod_cast this)
  refine ⟨fun _ => ?_, fun h1 i => ?_⟩
  · obtain ⟨i, hi, h2⟩ := Finset.exists_mem_eq_sup' ne fun i => ‖algebraMap ℚ_[p] (Qb p) (q.coeff i) * π ^ i‖
    exact ⟨_, by rw [key, h2, tm i hi]⟩
  · by_cases hi : i ∈ q.support
    · have h3 := (Finset.le_sup' (fun i => ‖algebraMap ℚ_[p] (Qb p) (q.coeff i) * π ^ i‖) hi).trans (key ▸ h1)
      rw [tm i hi, zpow_le_one_iff_right_of_lt_one₀ r0 r1] at h3
      rw [Padic.norm_le_one_iff_val_nonneg]
      have : (i : ℤ) < e := by exact_mod_cast lt i hi
      by_contra h4
      have : (q.coeff i).valuation ≤ -1 := by omega
      nlinarith
    · rw [notMem_support_iff.1 hi]
      simp

theorem exists_aeval_primitiveRoot_sub_one {ζ : Qb p} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k)) {x : Qb p} (hx : x ∈ ℚ_[p]⟮ζ⟯) :
    ∃ q : ℚ_[p][X], q.natDegree < p ^ (k - 1) * (p - 1) ∧ x = aeval (ζ - 1) q := by
  have h0 : 0 < p ^ k := pow_pos hp.out.pos _
  have hx' : x ∈ Algebra.adjoin ℚ_[p] {ζ} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic ζ)]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨q, rfl⟩ := hx'
  have rt : aeval ζ (cyclotomic (p ^ k) ℚ_[p]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic h0
  have dg : (cyclotomic (p ^ k) ℚ_[p]).natDegree = p ^ (k - 1) * (p - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hp.out hk]
  refine ⟨taylor 1 (q %ₘ cyclotomic (p ^ k) ℚ_[p]), ?_, ?_⟩
  · rw [natDegree_taylor, ← dg]
    refine natDegree_modByMonic_lt _ (cyclotomic.monic _ _) fun h => ?_
    have := (Nat.totient_pos.2 h0).ne'
    rw [← natDegree_cyclotomic (p ^ k) ℚ_[p], h] at this
    simp at this
  · rw [taylor_apply, aeval_comp]
    simp only [map_add, aeval_X, map_one, sub_add_cancel]
    exact (aeval_modByMonic_eq_self_of_root rt).symm

theorem cyclotomic_norm_eq_zpow_and_integers {ζ : Qb p} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k)) {x : Qb p} (hx : x ∈ ℚ_[p]⟮ζ⟯) :
    (x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ζ - 1‖ ^ n) ∧
      (‖x‖ ≤ 1 → ∃ q : ℤ_[p][X], x = q.eval₂ ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom) ζ) := by
  obtain ⟨q, hq, rfl⟩ := exists_aeval_primitiveRoot_sub_one hk hζ hx
  obtain ⟨h1, h2⟩ := norm_aeval_uniformizer_eq_zpow_and_coeff_le (norm_primitiveRoot_sub_one_pow₂ hk hζ) q hq
  refine ⟨fun h => h1 (by rintro rfl; simp at h), fun h => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ_[p], ∀ i, q.coeff i = c i := ⟨fun i => ⟨q.coeff i, h2 h i⟩, fun _ => rfl⟩
  refine ⟨∑ i ∈ q.support, C (c i) * (X - 1) ^ i, ?_⟩
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one, hc]
  rfl

theorem cyclotomic_uniformizer_and_integers : ForAllClosedCurveFields fun p _ X => ∀ k, 1 ≤ k → ‖X.ζ k - 1‖ ^ (p ^ (k - 1) * (p - 1)) = (p : ℝ)⁻¹ ∧ (∀ x ∈ ℚ_[p]⟮X.ζ k⟯, (x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖X.ζ k - 1‖ ^ n) ∧ (‖x‖ ≤ 1 → ∃ q : ℤ_[p][X], x = q.eval₂ ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom) (X.ζ k))) :=
  fun _ _ X _ k hk => ⟨norm_primitiveRoot_sub_one_pow₂ hk (X.ep k).1, fun _ hx => cyclotomic_norm_eq_zpow_and_integers hk (X.ep k).1 hx⟩
end ProPGrothendieck.SenTheoryCharts
