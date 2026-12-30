import Gln.GaussianModel.AllRanks.Ball.GapRadii

noncomputable section
namespace Grand.Ball
open Filter Topology Set MeasureTheory CompactlySupportedFunctions

section
variable {n : ℕ} {μ ν : Measure (Fin n → 𝔸)} [IsFiniteMeasureOnCompacts μ]

theorem map_eq_of_integral [IsFiniteMeasureOnCompacts ν] (f : (Fin n → 𝔸) ≃ₜ (Fin n → 𝔸)) (e : ∀ φ : CompactlySupportedFunctions n, ∫ u, φ (f u) ∂μ = ∫ u, φ u ∂ν) : μ.map f = ν :=
  have := Measure.Regular.map (μ := μ) f
  Measure.ext_of_integral_eq_on_compactlySupported fun φ => (f.measurableEmbedding.integral_map _).trans (e φ)

theorem eq_of_lintegral (e : ∀ φ : CompactlySupportedFunctions n, φ.Nonneg → .ofReal (∫ u, φ u ∂μ) = ∫⁻ u, .ofReal (φ u) ∂ν) : μ = ν := by
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K c => by
    obtain ⟨φ, p, o, -⟩ := exists_one c isOpen_univ (subset_univ _)
    exact (meas_le_lintegral₀ φ.continuous.measurable.ennreal_ofReal.aemeasurable fun u m => by simp [o u m]).trans_lt ((e φ p).symm.trans_lt ENNReal.ofReal_lt_top)⟩
  have key {φ : CompactlySupportedFunctions n} (p : φ.Nonneg) : ∫ u, φ u ∂μ = ∫ u, φ u ∂ν := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg p) (integral_nonneg p)).1
    ((e φ p).trans (ofReal_integral_eq_lintegral_ofReal φ.integrable (.of_forall p)).symm)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
  have := key (φ := φ ⊔ 0 - φ) fun u => sub_nonneg.2 (le_max_left (φ u) 0)
  simpa only [CompactlySupportedContinuousMap.sub_apply, integral_sub (φ ⊔ 0).integrable φ.integrable, key (φ := φ ⊔ 0) fun u => le_max_right (φ u) 0, sub_right_inj] using this

end

variable {X : Type*} [Space X] {σ : Meas X} {u : V X}

theorem exists_meas (σ : Meas X) : ∃ μ : Measure (V X), IsFiniteMeasureOnCompacts μ ∧ (Good σ → ∀ φ : CompactlySupportedFunctions _, ∫ u, φ u ∂μ = P σ φ 0) := by
  by_cases g : Good σ
  · exact ⟨_, inferInstance, fun _ => RealRMK.integral_rieszMeasure ⟨(dirac 0).toLinearMap ∘ₗ P σ, fun _ _ l => g.mono l 0⟩⟩
  · exact ⟨0, inferInstance, (absurd · g)⟩

def meas (σ : Meas X) : Measure (V X) := (exists_meas σ).choose
instance : IsFiniteMeasureOnCompacts (meas σ) := (exists_meas σ).choose_spec.1

namespace Good
variable (g : Good σ)
include g

theorem integral_eq (φ : CompactlySupportedFunctions _) : ∫ u, φ u ∂meas σ = P σ φ 0 := (exists_meas σ).choose_spec.2 g φ
theorem P_tor (φ u) : P σ φ (tor u) = ∫ v, φ (u + v) ∂meas σ := by simpa [P_tr g.linked, add_comm] using (g.integral_eq (tr (-u) φ)).symm

theorem map_smul {k} (g' : Good (push k σ)) : (meas σ).map ((k : ℚ) • ·) = meas (push k σ) := map_eq_of_integral (.smulOfNeZero (k : ℚ) k.ne_zero) fun φ =>
  (g.integral_eq (sc k φ)).trans (by simp [g'.integral_eq, (P_push g.linked k φ).2])

theorem map_add (e : dirac (tor u) ⊚ σ = σ) : (meas σ).map (u + ·) = meas σ := map_eq_of_integral (.addLeft u) fun φ => by
  have := g.integral_eq (tr (-u) φ)
  conv_rhs at this => rw [P_def, avg_tr, mul_swap _ (avg φ), mul_mul, ← e, ← mul_mul _ _ σ, dirac_mul_dirac, ← tor.map_add, neg_add_cancel, tor.map_zero, mul_swap _ σ, mul_unit]
  simpa [g.integral_eq, add_comm, P_def] using this

theorem mul_eq (e : (meas σ).map (u + ·) = meas σ) : dirac (tor u) ⊚ σ = σ := by
  have mem (τ) : τ ⊚ σ ∈ Linked X := fun φ => by convert (potential_mul_eq_conv_rev τ (g.linked φ)).1 using 1; ac_rfl
  suffices (dirac (tor u) - dirac 0) ⊚ σ = 0 by rwa [diff_mul, sub_eq_zero, mul_swap (dirac 0), mul_unit] at this
  have k (φ) : avg (tr u φ - φ) = avg φ ⊚ (dirac (tor u) - dirac 0) := by rw [map_sub, avg_tr, mul_diff, mul_unit, mul_swap]
  have z (φ : CompactlySupportedFunctions _) : P σ (tr u φ - φ) 0 = 0 := by
    rw [map_sub, ContinuousMap.sub_apply, sub_eq_zero, ← g.integral_eq, ← e, (measurableEmbedding_addLeft u).integral_map]; simpa using g.integral_eq φ
  generalize dirac (tor u) - dirac 0 = τ at k
  refine eq_zero_of_P (mem τ) fun φ => ?_
  rw [P_def, ← mul_mul, eq_zero_of_P (mem (avg φ ⊚ τ)) fun ψ => ?_, map_zero]
  ext x
  have c := g.cauchy (g.linked (tr u φ - φ)) (g.linked (sc (-1) ψ)) x
  rw [show avg (tr u φ - φ) ⊚ rev (avg (tr u φ - φ)) = avg (cor φ (tr u φ - φ)) ⊚ τ by rw [avg_cor, k]; ac_rfl, ← k, ← P_def, z, zero_mul, sq_nonpos_iff,
    avg_sc, push_push, mul_inv_cancel, push_one, k] at c
  rw [P_def, ← mul_mul, mul_swap (avg ψ)]; exact c

theorem ae_mem {f : Idem X} (k : Under σ f) (o : σ 1 = 0) : ∀ᵐ u ∂meas σ, f.1 + tor u = f := measure_null_of_locally_null _ fun u m => by
  obtain ⟨K, c, a, b⟩ := exists_compact_subset (isOpen_ne_fun ((continuous_const_add f.1).comp continuous_tor) continuous_const) m
  obtain ⟨φ, p, one, s, -⟩ := exists_one isCompact_singleton isOpen_interior (singleton_subset_iff.2 a)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (φ.continuous.continuousAt.eventually_ne (ne_zero_of_eq_one (one u rfl))), (integral_eq_zero_iff_of_nonneg p φ.integrable).1 <|
    (g.integral_eq φ).trans (k.P_eq_zero g.linked o fun v i => by simpa using b (closure_minimal (fun v n => interior_subset (s v n)) c.isClosed i))⟩

end Good

theorem meas_zero : meas (0 : Meas X) = 0 := Measure.ext_of_integral_eq_on_compactlySupported (by simp [Good.zero.integral_eq])

theorem meas_le_len {K : Set (V X)} (c : IsCompact K) : ∃ C > 0, ∀ σ : Meas X, Good σ → ∀ u, meas σ ((u + ·) ⁻¹' K) ≤ .ofReal (C * len σ) := by
  obtain ⟨φ, p, o, -⟩ := exists_one c isOpen_univ (subset_univ _)
  obtain ⟨C, pos, l⟩ := exists_le_len φ
  refine ⟨C, pos, fun σ g u => ((tr (-u) φ).integrable.measure_le_integral (.of_forall fun _ => p _) fun v m => ?_).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · simpa [add_comm] using (o _ m).ge
  · rw [g.integral_eq, P_tr g.linked]; exact le_of_abs_le ((abs_le_norm (P σ φ) _).trans (l σ g))

theorem integral_le_meas {φ : CompactlySupportedFunctions (Space.n X)} {U : Set (V X)} (s : ∀ u, φ u ≠ 0 → u ∈ U) (l : ∀ u, φ u ≤ 1) (g : Good σ) : .ofReal (P σ φ 0) ≤ meas σ U :=
  g.integral_eq φ ▸ integral_le_measure (fun u _ => l u) fun u n => (by_contra fun z => n (s u z) : φ u = 0).le

theorem len_le_meas {U : Set (V X)} (m : U ∈ 𝓝 0) : ∃ c > 0, ∀ σ : Meas X, Good σ → .ofReal (c * len σ) ≤ meas σ U := by
  obtain ⟨φ, p, o, s, l⟩ := exists_one isCompact_singleton isOpen_interior (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 m))
  obtain ⟨c, pos, k⟩ := exists_len_le p (ne_zero_of_eq_one (o 0 rfl))
  exact ⟨c, pos, fun σ g => (ENNReal.ofReal_le_ofReal (by simpa using k.self_of_nhds σ g)).trans (integral_le_meas (fun u n => interior_subset (s u n)) l g)⟩

end Grand.Ball
