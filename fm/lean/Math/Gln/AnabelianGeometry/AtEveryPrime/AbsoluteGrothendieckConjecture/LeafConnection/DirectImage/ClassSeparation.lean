import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

theorem m1_add_atEveryPrime : ∀ i a b, Z.β i (a + b) = Z.β i a + Z.β i b := tangentForm_add_atEveryPrime Z.M Z.tan

theorem m1_sub_atEveryPrime (i : Fin (m + 1)) (a b : Fin Z.M.h → ℤ_[p]) : Z.β i (a - b) = Z.β i a - Z.β i b :=
  thickLeaf_beta_sub (m1_add_atEveryPrime Z) i a b

theorem beta_prime_pow_smul_level_atEveryPrime (i : Fin (m + 1)) (k : ℕ) (a : Fin Z.M.h → ℤ_[p]) :
    Z.β i ((p : ℤ_[p]) ^ k • a) = (p : Z.G.CC) ^ k * Z.β i a := by
  refine (tan_smul_atEveryPrime Z.M Z.tan i ((p : ℤ_[p]) ^ k) a).trans ?_
  simp

theorem prime_pow_smul_mem_powerDivisibleExponents_atEveryPrime (a : Fin Z.M.h → ℤ_[p]) : (p : ℤ_[p]) ^ Z.j • a ∈ PowerDivisibleExponents Z.j Z.β := ⟨a, beta_prime_pow_smul_level_atEveryPrime Z 0 _ a⟩

theorem class_index_eq_of_sub_mem_Aj_atEveryPrime {k k' : Fin Z.Nx} {a b : Fin Z.M.h → ℤ_[p]} (ha : a - Z.ξ k ∈ PowerDivisibleExponents Z.j Z.β)
    (hb : b - Z.ξ k' ∈ PowerDivisibleExponents Z.j Z.β) (hab : a - b ∈ PowerDivisibleExponents Z.j Z.β) : k = k' := by
  refine (Z.reps a).unique ha ?_
  have := add_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) Z.j _ hab _ hb
  rwa [sub_add_sub_cancel] at this

theorem m1_set_atEveryPrime {r : Fin (m + 1) → ℝ} (hG : Gen Z.β r) : ∃ Ξ, thickLeafComponentSetting Z.G.io Z.β r Ξ :=
  Set_exists Z.tan.1 (fun i => (Z.tan.2.2 i).2.1) fun i => (hG i).1

theorem exists_radius_eq_scaled_base_radius_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    ∃ k : ℕ, rd p Z.R Z.δ n a i = pr p k (rd p Z.R Z.δ 0 0) i := by
  refine Fin.cases ⟨n, ?_⟩ (fun i => ⟨n - (a i).toNat, ?_⟩) i
  · simp [rd, pr]
  · simp only [rd, pr, Fin.cons_succ, zpow_natCast]; simp; ring

theorem m1_gen_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : Gen Z.β (rd p Z.R Z.δ n a) := fun i => by
  obtain ⟨k, hk⟩ := exists_radius_eq_scaled_base_radius_atEveryPrime Z n a i
  rw [hk]; exact Z.gen k i

theorem m1_gen_lev_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : Gen (lev Z.j Z.β) (rd p Z.R Z.δ n a) := fun i => by
  refine ⟨(m1_gen_atEveryPrime Z n a i).1, (m1_gen_atEveryPrime Z n a i).2.1, ?_⟩
  refine Fin.cases (fun x => ?_) (fun i => (m1_gen_atEveryPrime Z n a i.succ).2.2) i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have := (Z.gen ((n : ℤ) - Z.j) 0).2.2 x
  refine fun e => this (Eq.trans ?_ e)
  simp only [rd, pr, lev, Fin.cons_zero, norm_mul, norm_pow, Z.G.norm_p, zpow_sub₀ hp, zpow_natCast, inv_pow]
  field_simp

theorem m1_big_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (x : Fin Z.M.h → ℤ_[p])
    (hx : rd p Z.R Z.δ n a 0 * ‖Z.β 0 x‖ < expConvergenceRadius p) : x ∈ PowerDivisibleExponents Z.j Z.β := by
  refine Z.big x (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hx)
  have hR : 0 < Z.R := by simpa [rd] using (m1_gen_atEveryPrime Z 0 0 0).1
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  simpa [rd] using le_mul_of_one_le_left hR.le (one_le_pow₀ hp (n := n))

theorem m1_uniq_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) {ι : Type} (T : Fin Z.Nx → Finset ι)
    (c : Fin Z.Nx → ι → Fin (m + 1) → Fin Z.M.h → ℤ_[p]) (g : Fin Z.Nx → ι → PS m Z.G.CC)
    (hg : ∀ k, ∀ t ∈ T k, MvPowerSeries.IsRestricted (rd p Z.R Z.δ n a) (g k t))
    (hc : ∀ k, ∀ t ∈ T k, c k t 0 - Z.ξ k ∈ PowerDivisibleExponents Z.j Z.β)
    (h0 : ∑ k, ∑ t ∈ T k, ex (fun i => Z.β i (c k t i)) * g k t = 0) (k : Fin Z.Nx) :
    ∑ t ∈ T k, ex (fun i => Z.β i (c k t i)) * g k t = 0 := by
  classical
  obtain ⟨Ξ, S⟩ := m1_set_atEveryPrime Z (m1_gen_atEveryPrime Z n a)
  have key := m1_sep S (m1_gen_atEveryPrime Z n a) (Finset.univ.sigma T) (fun x => c x.1 x.2) (fun x => g x.1 x.2)
    (fun x => x.1) (fun x hx => hg _ _ (Finset.mem_sigma.mp hx).2)
    (fun x hx y hy hxy => class_index_eq_of_sub_mem_Aj_atEveryPrime Z (hc _ _ (Finset.mem_sigma.mp hx).2) (hc _ _ (Finset.mem_sigma.mp hy).2)
      (m1_big_atEveryPrime Z n a _ hxy)) (by rw [Finset.sum_sigma]; exact h0) k
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)] at key
  simpa using key

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
