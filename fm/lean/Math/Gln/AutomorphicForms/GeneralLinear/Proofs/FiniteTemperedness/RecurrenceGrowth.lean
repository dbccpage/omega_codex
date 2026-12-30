import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShiftSequenceGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def sh : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)

theorem sh_pow (i : ℕ) (a : ℕ → ℂ) (j : ℕ) : (sh ^ i) a j = a (j + i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact (ih (j + 1)).trans (by congr 1; omega)

theorem ev_sh (p : ℂ[X]) {D : ℕ} (h : p.natDegree ≤ D) (a : ℕ → ℂ) (j : ℕ) : aeval sh p a j = ∑ i ∈ Finset.range (D + 1), p.coeff i * a (j + i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h), LinearMap.sum_apply, Finset.sum_apply]
  simp [sh_pow]

theorem grow {r : ℝ} (hr : 0 < r) (e : ℕ) : ∀ (g : ℂ[X]) (a : ℕ → ℂ) (M : ℝ), g.Monic → g.natDegree = e → (∀ z, g.IsRoot z → ‖z‖ * r ≤ 1) → aeval sh g a = 0 → 0 ≤ M →
    (∀ i < e, ‖a i‖ * r ^ i ≤ M) → ∀ j : ℕ, ‖a j‖ * r ^ j ≤ 2 ^ e * ((j : ℝ) + 1) ^ e * M := by
  induction e with
  | zero =>
    intro g a M h1 h2 _ h4 hM _ j
    rw [h1.natDegree_eq_zero.1 h2, map_one, Module.End.one_apply] at h4
    simpa [h4] using hM
  | succ e ih =>
    intro g a M h1 h2 h3 h4 hM h5
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (by rw [degree_eq_natDegree h1.ne_zero, h2]; exact_mod_cast Nat.succ_ne_zero e)
    obtain ⟨g', rfl⟩ := dvd_iff_isRoot.2 hz
    have m' := (monic_X_sub_C z).of_mul_monic_left h1
    have hb : ∀ j, aeval sh (X - C z) a j = a (j + 1) - z * a j := fun j => by simp [sh]
    have st : ∀ j, ‖z * a j‖ * r ^ (j + 1) ≤ ‖a j‖ * r ^ j := fun j => by
      have := mul_le_mul_of_nonneg_right (h3 z hz) (show 0 ≤ ‖a j‖ * r ^ j by positivity)
      rw [norm_mul, pow_succ]; linarith
    have := ih g' (fun j => r * aeval sh (X - C z) a j) (2 * M) m' (by rw [(monic_X_sub_C z).natDegree_mul m', natDegree_X_sub_C] at h2; omega)
      (fun w hw => h3 w (by rw [IsRoot, eval_mul, hw, mul_zero])) (by
        rw [mul_comm, map_mul, Module.End.mul_apply] at h4
        exact (map_smul (aeval sh g') (r : ℂ) _).trans (by rw [h4, smul_zero])) (by positivity) fun i hi => by
      have := mul_le_mul_of_nonneg_right (norm_sub_le (a (i + 1)) (z * a i)) (show 0 ≤ r ^ (i + 1) by positivity)
      have := st i
      have := h5 i (by omega)
      have := h5 (i + 1) (by omega)
      rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm r, mul_assoc, ← pow_succ']; linarith
    intro j
    induction j with
    | zero =>
      refine (h5 0 (by omega)).trans (le_mul_of_one_le_left hM ?_)
      simpa using one_le_pow₀ one_le_two
    | succ j ihj =>
      have h6 := this j
      rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm r, mul_assoc, ← pow_succ'] at h6
      have h7 := mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (a (j + 1)) (z * a j)) (show 0 ≤ r ^ (j + 1) by positivity)
      have h8 := st j
      have h9 : ((j : ℝ) + 1) ^ e * (j + 1 + 1) ≤ (j + 1 + 1) ^ (e + 1) := by rw [pow_succ]; gcongr; linarith
      have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 ^ (e + 1) * M by positivity)
      push_cast
      rw [pow_succ ((j : ℝ) + 1)] at ihj
      rw [pow_succ 2] at *
      nlinarith

theorem main : FiniteTemperedness.RecurrenceSequenceGrowth := by
  intro D
  refine ⟨4 ^ D, fun r c k₀ p hr h1 h2 h3 ⟨Q, j₁, q1, q2⟩ j => ?_⟩
  let a : ℕ → ℂ := fun j => c (k₀ + j)
  have a1 : aeval sh p a = 0 := funext fun j => by
    rw [ev_sh p h2.le]
    simpa [a, add_assoc] using h3 (k₀ + j) (by omega)
  have Q0 : Q ≠ 0 := by rintro rfl; exact q1 0 (by simpa using hr) (by simp)
  have a2 : aeval sh (X ^ (j₁ - k₀).toNat * Q.reverse) a = 0 := funext fun j => by
    rw [map_mul, Module.End.mul_apply, aeval_X_pow, sh_pow, ev_sh _ Q.reverse_natDegree_le, ← Finset.sum_range_reflect, Pi.zero_apply,
      ← q2 (k₀ + j + (j₁ - k₀).toNat + Q.natDegree) (by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 1
    · congr 1; omega
    · show c _ = _
      congr 1; push_cast [Nat.cast_sub (show i ≤ Q.natDegree by omega)]; omega
  let g := gcd p (X ^ (j₁ - k₀).toNat * Q.reverse)
  have g1 : g.Monic := by
    have : normalize g = g := normalize_gcd _ _
    rw [← this]; exact monic_normalize (gcd_ne_zero_of_left h1.ne_zero)
  have g2 : g.natDegree ≤ D := h2 ▸ natDegree_le_of_dvd (gcd_dvd_left _ _) h1.ne_zero
  have g3 : aeval sh g a = 0 := by
    obtain ⟨x, y, e⟩ := exists_gcd_eq_mul_add_mul p (X ^ (j₁ - k₀).toNat * Q.reverse)
    rw [show g = _ from e, mul_comm p, mul_comm _ y, map_add, map_mul, map_mul _ y, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, a1, a2]; simp
  have g4 : ∀ z, g.IsRoot z → ‖z‖ * r ≤ 1 := fun z hz => by
    by_cases z0 : z = 0
    · simp [z0]
    have := hz.dvd (gcd_dvd_right _ _)
    rw [IsRoot, eval_mul, eval_pow, eval_X, mul_eq_zero, or_iff_right (pow_ne_zero _ z0)] at this
    let _ := invertibleOfNonzero (inv_ne_zero z0)
    have e := (eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ Q).1 (by rw [invOf_eq_inv, inv_inv]; exact this)
    have := not_lt.1 fun h => q1 z⁻¹ h e
    rw [norm_inv] at this
    have zp := norm_pos_iff.2 z0
    calc _ ≤ ‖z‖ * ‖z‖⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ zp.ne'
  set S := ∑ i ∈ Finset.range D, (‖c (k₀ + i)‖ * r ^ i) ^ 2
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := grow hr _ g a √S g1 rfl g4 g3 (Real.sqrt_nonneg _) (fun i hi => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i : ℕ => (‖c (k₀ + i)‖ * r ^ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega)))) j
  have j1 : (1 : ℝ) ≤ j + 1 := by simp
  calc _ ≤ (2 ^ D * ((j : ℝ) + 1) ^ D * √S) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) (this.trans ?_) 2
        gcongr; exact one_le_two
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt S0, ← pow_mul, ← pow_mul, mul_comm D, pow_mul]; norm_num

end GeneralLinearForms.Proofs₂.ShiftSequenceGrowth
