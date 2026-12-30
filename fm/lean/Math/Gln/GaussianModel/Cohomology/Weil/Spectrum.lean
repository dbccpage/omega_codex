import Gln.GaussianModel.Cohomology.Weil.PowerSums
import Gln.GaussianModel.Cohomology.Weil.Weights

namespace GaussianCohomology.Weil

open Module Polynomial
open scoped Classical ComplexConjugate

theorem trace_pow_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : End ℂ V) (j : ℕ) :
    (f ^ j).trace ℂ V = powerSum f.charpoly.roots j := by
  have ind := f.independent_maxGenEigenspace
  have maps (z) := f.mapsTo_maxGenEigenspace_of_comm (.refl f) z
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind f.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep ind) (f.mapsTo_maxGenEigenspace_of_comm (.self_pow f j)), powerSum, Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun z => ?_) fun z _ => ?_
  · rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]; simp
  rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine (congrArg _ (End.pow_restrict j (maps z)).symm).trans ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ', ← mul_smul_comm, ← ih]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self _ j) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Φ : End ℝ V} {α : ℂ}

theorem quad_pow {x : V} (h : quad Φ α x = 0) (n : ℕ) : quad (Φ ^ n) (α ^ n) x = 0 := by
  let P (α : ℂ) : ℝ[X] := X * X - (2 * α.re) • X + ‖α‖ ^ 2 • 1
  have a (Φ : End ℝ V) (α) : aeval Φ (P α) = quad Φ α := by simp [P, quad]
  have b (α) : (P α).map (algebraMap ℝ ℂ) = (X - C α) * (X - C (conj α)) := Polynomial.funext fun z => by
    have := Complex.add_conj α
    simp [P] at this ⊢
    linear_combination z * this - Complex.mul_conj' α
  obtain ⟨Q, e⟩ : P α ∣ (P (α ^ n)).comp (X ^ n) := by
    rw [← map_dvd_map' (algebraMap ℝ ℂ), map_comp, b, b]
    simpa using mul_dvd_mul (sub_dvd_pow_sub_pow X (C α) n) (sub_dvd_pow_sub_pow X (C (conj α)) n)
  simpa [aeval_comp, a, h] using congr(aeval Φ $(e.trans (mul_comm ..)) x)

variable [FiniteDimensional ℝ V]

noncomputable def spec (Φ : End ℝ V) : Multiset ℂ := (Φ.baseChange ℂ).charpoly.roots

theorem powerSum_spec (Φ : End ℝ V) (r : ℕ) : powerSum (spec Φ) r = (Φ ^ r).trace ℝ V := by
  rw [spec, ← trace_pow_complex, ← LinearMap.baseChange_pow, LinearMap.trace_baseChange]; rfl

theorem mem_spec : α ∈ spec Φ ↔ Eigen Φ α := by
  have a : (quad Φ α).baseChange ℂ = (algebraMap ℂ _ α - Φ.baseChange ℂ) * (algebraMap ℂ _ (conj α) - Φ.baseChange ℂ) := by
    rw [quad, LinearMap.baseChange_add, LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_smul, LinearMap.baseChange_mul,
      LinearMap.baseChange_one, ← algebraMap_smul ℂ (2 * α.re), ← algebraMap_smul ℂ (‖α‖ ^ 2), Complex.coe_algebraMap, ← Complex.add_conj,
      Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have b := congr(LinearMap.det $a)
  rw [LinearMap.det_baseChange, map_mul, ← LinearMap.eval_charpoly, ← LinearMap.eval_charpoly] at b
  rw [spec, mem_roots (LinearMap.charpoly_monic _).ne_zero, IsRoot]
  simp only [LinearMap.charpoly_baseChange, eval_map_algebraMap, aeval_conj] at b ⊢
  refine .trans (by simpa using congr($b = 0).symm) ((LinearMap.det_eq_zero_iff_ker_ne_bot (f := quad Φ α)).trans ?_)
  simp only [Submodule.ne_bot_iff, Eigen, LinearMap.mem_ker, and_comm]

theorem exists_half {J K : End ℝ V} (hJ : J * J = -1) (hK : K * K = -1) (anti : K * J = -(J * K)) (cJ : Commute J Φ) (cK : Commute K Φ)
    (inj : ¬ Eigen Φ 0) : ∃ t, spec Φ = t + t := by
  have zero (r : ℕ) : (J * Φ ^ r).trace ℝ V = 0 := by
    have := LinearMap.trace_mul_comm ℝ K (J * Φ ^ r * K)
    rw [mul_assoc _ K, hK, mul_assoc J, ← cK.pow_right, ← mul_assoc, anti, neg_mul, mul_assoc, ← mul_assoc K, hK] at this
    simpa [self_eq_neg] using this
  let e : End ℂ (TensorProduct ℝ ℂ V) := (2⁻¹ : ℂ) • (1 + Complex.I • J.baseChange ℂ)
  have idem : IsIdempotentElem e := by
    simp only [IsIdempotentElem, e, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← LinearMap.baseChange_mul, hJ,
      LinearMap.baseChange_neg, LinearMap.baseChange_one]
    match_scalars <;> grind [Complex.I_sq]
  have c : Commute e (Φ.baseChange ℂ) := ((Commute.one_left _).add_left ((cJ.map (End.baseChangeHom ℝ ℂ V)).smul_left _)).smul_left _
  let t := (e * Φ.baseChange ℂ).charpoly.roots
  have : spec Φ + .replicate (finrank ℝ V) 0 = t + t := eq_of_powerSum fun r => by
    simp only [powerSum_add, powerSum_spec, t, ← trace_pow_complex]
    obtain _ | r := r
    · simp [powerSum]
    rw [c.mul_pow, idem.pow_succ_eq]
    simp only [e, add_mul, smul_mul_assoc, one_mul, ← LinearMap.baseChange_pow, ← LinearMap.baseChange_mul, map_add, map_smul,
      LinearMap.trace_baseChange, zero]
    simp [powerSum]; ring
  refine ⟨t.filter (· ≠ 0), ?_⟩
  rw [← Multiset.filter_add, ← this, Multiset.filter_add, Multiset.filter_eq_self.2 (by rintro _ m rfl; exact inj (mem_spec.1 m))]
  simp [Multiset.filter_eq_nil, Multiset.mem_replicate]

end GaussianCohomology.Weil
