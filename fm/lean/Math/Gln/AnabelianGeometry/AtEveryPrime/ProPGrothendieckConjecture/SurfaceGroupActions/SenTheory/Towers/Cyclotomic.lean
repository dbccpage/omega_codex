import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Cyclotomic
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_primitiveRoot_prime_pow_sub_one_bounds {ζ : Qb p} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 ∧ ∀ n ≤ p ^ (k - 1), ‖ζ - 1‖⁻¹ ^ n ≤ p := by
  have h := norm_primitiveRoot_sub_one_pow₂ hk hζ
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have r0 : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (hζ.sub_one_ne_zero (Nat.one_lt_pow (by omega) hp.out.one_lt))
  have r1 : ‖ζ - 1‖ < 1 := by
    by_contra h'
    have := one_le_pow₀ (not_lt.1 h') (n := p ^ (k - 1) * (p - 1))
    rw [h] at this
    exact absurd (inv_lt_one_of_one_lt₀ p1) (not_lt.2 this)
  refine ⟨r0, r1, fun n e => ?_⟩
  rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity), ← h]
  exact pow_le_pow_of_le_one r0.le r1.le (e.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt)))

theorem isFixedAddCoboundary_rootOfUnity {k : ℕ} (hk : 2 ≤ k) {g : padicAbsGaloisGroup p} (hg : (padicCyclotomicChar g : ℤ_[p]) = 1 + p ^ k) (j : ℕ) {μ : Qb p} (h : μ ^ p ^ j = 1) :
    (j ≤ k → g μ = μ) ∧ isFixedAddCoboundary g μ p := by
  have hg' : (padicCyclotomicChar g : ℤ_[p]) = (1 + p ^ k : ℕ) := by rw [hg]; simp
  have fx : ∀ {j : ℕ} {μ : Qb p}, μ ^ p ^ j = 1 → j ≤ k → g μ = μ := by
    intro j μ h hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [apply_rootOfUnity_eq_pow_padicCyclotomicChar hg' h, pow_add, pow_add, pow_mul, h]
    simp
  have n1 : ‖μ‖ = 1 := AbsoluteGrothendieck.GaussFields.H1.af1_norm_root_one (pow_ne_zero _ hp.out.ne_zero) h
  refine ⟨fx h, ?_⟩
  have base : ∀ {j : ℕ}, μ ^ p ^ j = 1 → j ≤ k → isFixedAddCoboundary g μ p := fun h hj =>
    ⟨μ, rootOfUnity_mem_padicCyclotomicTower h, 0, zero_mem _, fx h hj, by simp, by rw [n1]; exact_mod_cast hp.out.pos, by simp⟩
  induction j with
  | zero => exact base h k.zero_le
  | succ j ih =>
    by_cases h1 : μ ^ p ^ j = 1
    · exact ih h1
    by_cases hj : j + 1 ≤ k
    · exact base h hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    have w1 : (μ ^ p ^ (k + i)) ^ p ^ 1 = 1 := by rw [← pow_mul, ← pow_add, h]
    have w2 : IsPrimitiveRoot (μ ^ p ^ (k + i)) (p ^ 1) := by
      rw [pow_one] at w1 ⊢
      have := IsPrimitiveRoot.orderOf (μ ^ p ^ (k + i))
      rwa [orderOf_eq_prime w1 h1] at this
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := p ^ k) (v := p) hp.out (dvd_pow_self _ (by omega)) (by
      have := hp.out.two_le
      rw [Nat.cast_id, ← pow_succ', ← pow_succ, ← pow_mul]
      exact pow_dvd_pow _ (by nlinarith)) 1 i
    have a1 : (g ^ p ^ i) μ = μ * μ ^ p ^ (k + i) := by
      rw [apply_rootOfUnity_eq_pow_padicCyclotomicChar (c := 1 + p ^ (k + i) + p ^ (k + i + 1) * y) _ h, pow_add, pow_add, pow_mul, h, one_pow, pow_one, mul_one]
      rw [map_pow, Units.val_pow_eq_pow_val, hg', ← Nat.cast_pow]
      congr 1
      rw [mul_one, Nat.cast_id] at hy
      rw [hy]
      ring
    obtain ⟨r0, -, r2⟩ := norm_primitiveRoot_prime_pow_sub_one_bounds le_rfl w2
    have := isFixedAddCoboundary_mul (isFixedAddCoboundary_pow_sub g (rootOfUnity_mem_padicCyclotomicTower h) (p ^ i)) (u := (μ ^ p ^ (k + i) - 1)⁻¹) (d := p) (inv_mem (sub_mem (rootOfUnity_mem_padicCyclotomicTower w1) (one_mem _)))
      (by rw [map_inv₀, map_sub, map_one, fx w1 (by omega)]) (by rw [n1, mul_one, norm_inv]; exact (pow_one _).symm.trans_le (r2 1 (by simp)))
    rwa [a1, ← mul_sub_one, mul_comm μ, inv_mul_cancel_left₀ (norm_pos_iff.1 r0)] at this

theorem isFixedAddCoboundary_of_mem_padicCyclotomicTower₂ (X : ClosedCurveField p) {k : ℕ} (hk : 2 ≤ k) {g : padicAbsGaloisGroup p} (hg : (padicCyclotomicChar g : ℤ_[p]) = 1 + p ^ k) {f : Qb p} (hf : f ∈ padicCyclotomicTower p) :
    isFixedAddCoboundary g f (p * √p * ‖f‖) := by
  have one : ∀ f ∈ padicCyclotomicTower p, ‖f‖ ≤ 1 → isFixedAddCoboundary g f p := by
    intro f hf h1
    obtain ⟨m, hm, hf'⟩ := exists_mem_adjoin_zeta_of_mem_padicCyclotomicTower X 1 hf
    obtain ⟨q, rfl⟩ := (cyclotomic_norm_eq_zpow_and_integers hm (X.ep m).1 hf').2 h1
    clear hf hf' h1
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [eval₂_add]; exact isFixedAddCoboundary_add hq hr
    | monomial n a =>
      rw [eval₂_monomial]
      refine isFixedAddCoboundary_mul (isFixedAddCoboundary_rootOfUnity hk hg m (by rw [← pow_mul, mul_comm, pow_mul, (X.ep m).1.pow_eq_one, one_pow])).2
        (IntermediateField.algebraMap_mem _ _) (g.commutes _) (mul_le_of_le_one_left (Nat.cast_nonneg _) ?_)
      rw [RingHom.comp_apply, norm_algebraMap']
      exact a.2
  by_cases f0 : f = 0
  · subst f0
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp, by simp⟩
  obtain ⟨r0, r1, r2⟩ := norm_primitiveRoot_prime_pow_sub_one_bounds (one_le_two.trans hk) (X.ep k).1
  obtain ⟨n, n1, n2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 f0) ((one_lt_inv₀ r0).2 r1)
  have u1 : (X.ζ k - 1)⁻¹ ^ (n + 1) ∈ padicCyclotomicTower p := zpow_mem (inv_mem (sub_mem (rootOfUnity_mem_padicCyclotomicTower (X.ep k).1.pow_eq_one) (one_mem _))) _
  have u0 : (X.ζ k - 1)⁻¹ ^ (n + 1) ≠ 0 := zpow_ne_zero _ (inv_ne_zero (norm_pos_iff.1 r0))
  have := isFixedAddCoboundary_mul (one _ (mul_mem (inv_mem u1) hf) ?_) u1 (d := p * √p * ‖f‖)
    (by rw [map_zpow₀, map_inv₀, map_sub, map_one, (isFixedAddCoboundary_rootOfUnity hk hg k (X.ep k).1.pow_eq_one).1 le_rfl]) ?_
  · rwa [mul_inv_cancel_left₀ u0] at this
  · rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 u0), mul_one, norm_zpow, norm_inv]
    exact n2
  · rw [norm_zpow, norm_inv, zpow_add_one₀ (by positivity), mul_assoc, mul_comm (p * √p : ℝ)]
    refine mul_le_mul n1.le ?_ (by positivity) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (r2 2 (hp.out.two_le.trans (Nat.le_self_pow (by omega) p)))) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

theorem cyclic_auxiliary_statement_holds_atEveryPrime : CyclotomicTowerNormsAtEveryPrime := by
  intro p _ X h2 k hk
  refine ⟨(cyclotomic_uniformizer_and_integers_atEveryPrime p X h2 k hk).1, (cyclotomic_uniformizer_and_integers_atEveryPrime p X h2 k hk).2, fun k2 g hg => ⟨fun f hf M hM => ?_, fun y _ hy => ?_⟩⟩
  · obtain ⟨a, ha, y, hy, h1, h3, h4, h5⟩ := isFixedAddCoboundary_of_mem_padicCyclotomicTower₂ X k2 hg (f := f) ((mem_fixedField_iff _ _).2 hf.2)
    have : p * √p * ‖f‖ ≤ p * √p * M := mul_le_mul_of_nonneg_left hM (by positivity)
    exact ⟨a, ⟨trivial, (mem_fixedField_iff _ _).1 ha⟩, y, ⟨trivial, (mem_fixedField_iff _ _).1 hy⟩, h1, h3, h4.trans this, h5.trans this⟩
  · obtain ⟨n, hn, h⟩ := exists_pow_smul_eq_of_isIntegral g (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y)
    exact smul_eq_self_of_pow_smul_eq_of_smul_sub_eq g y hn h hy

end ProPGrothendieck.SenTheoryCharts
