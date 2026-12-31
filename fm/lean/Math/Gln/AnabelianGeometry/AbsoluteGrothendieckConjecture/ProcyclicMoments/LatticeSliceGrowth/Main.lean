import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Basic

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem latticePass_of_slice_bounds (hW : WeightedBoundLemma p) (hT : AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.ScalarOrbitSumBound p) (h1 : SliceOrbitPartitionTrace p)
    (hS : Split_Cut p) (h2 : SliceBoundHigherOrder p) (h3 : SliceBoundOrderOne p) : LatticePass p := by
  intro ι _ μ Ψ s s'' k C₀ hD x f hf
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun i hO => ?_, fun hO => ?_⟩
  · obtain ⟨m, hm⟩ := h2 hW ι μ Ψ s s'' k C₀ hD i hO
    refine hS ι μ s s'' k C₀ x _ (by positivity) (fun y₀ g hg => ?_) f hf
    obtain ⟨g', hg'⟩ := SLc_ind s s'' k C₀ m y₀ x
    have a1 := h1 ι μ Ψ s s'' k C₀ hD hT y₀ m x g g' hg hg'
    have a2 := hm y₀ x g' hg'
    have e : (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) *
        ((p : ℝ) ^ (2 * m + k + C₀ + i + 2) * (Fintype.card ι : ℝ) ^ i) =
        (p : ℝ) ^ (k + C₀ + i + 3) * (Fintype.card ι : ℝ) ^ i := by
      have : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast]
      have h2m : (p : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hp0.ne'
      rw [show 2 * m + k + C₀ + i + 2 = 2 * m + (k + C₀ + i + 2) by ring, pow_add,
        show k + C₀ + i + 3 = (k + C₀ + i + 2) + 1 by ring, pow_succ]
      field_simp
      ring
    calc ‖μ g‖ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * ‖μ g'‖ := a1
      _ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) *
          ((p : ℝ) ^ (2 * m + k + C₀ + i + 2) * (Fintype.card ι : ℝ) ^ i) := by
        gcongr
      _ = _ := e
  · obtain ⟨C, m₀, hC⟩ := h3 ι μ Ψ s s'' k C₀ hD hO
    set D : ℝ := max C 0 * (p : ℝ) ^ (k + 1) with hDdef
    have key : ∀ m ≥ m₀, ‖μ f‖ ≤ D * ((p : ℝ)⁻¹) ^ m := by
      intro m hm
      have hB : 0 ≤ D * ((p : ℝ)⁻¹) ^ m := by positivity
      refine hS ι μ s s'' k C₀ x _ hB (fun y₀ g hg => ?_) f hf
      obtain ⟨g', hg'⟩ := SLc_ind s s'' k C₀ m y₀ x
      have a1 := h1 ι μ Ψ s s'' k C₀ hD hT y₀ m x g g' hg hg'
      have a2 := hC m hm y₀ x g' hg'
      have a3 : ‖μ g'‖ ≤ max C 0 * (p : ℝ) ^ (m + k) :=
        a2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have e : (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * (max C 0 * (p : ℝ) ^ (m + k)) =
          D * ((p : ℝ)⁻¹) ^ m := by
        have : (2 * (m : ℤ)) = ((m + m : ℕ) : ℤ) := by push_cast; ring
        rw [this, zpow_neg, zpow_natCast, hDdef, inv_pow, pow_add, pow_add, pow_succ]
        have hm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ hp0.ne'
        field_simp
      calc ‖μ g‖ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * ‖μ g'‖ := a1
        _ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * (max C 0 * (p : ℝ) ^ (m + k)) := by
          gcongr
        _ = _ := e
    have ht : Tendsto (fun m : ℕ => D * ((p : ℝ)⁻¹) ^ m) atTop (𝓝 (D * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).const_mul D
    have hle : ‖μ f‖ ≤ D * 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨m₀, key⟩)
    rw [mul_zero] at hle
    exact norm_le_zero_iff.1 hle

theorem cell_mass_eq_zero_of_ordOn_one (hT : AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.ScalarOrbitSumBound p) (h1 : SliceOrbitPartitionTrace p) (hS : Split_Cut p)
    (h3 : SliceBoundOrderOne p) :
    ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
      (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
      ∀ x f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) → OrdOn p μ (FormCongruentOneSet p s k) 1 → μ f = 0 := by
  intro ι _ μ Ψ s s'' k C₀ hD x f hf hO
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨C, m₀, hC⟩ := h3 ι μ Ψ s s'' k C₀ hD hO
  set D : ℝ := max C 0 * (p : ℝ) ^ (k + 1) with hDdef
  have key : ∀ m ≥ m₀, ‖μ f‖ ≤ D * ((p : ℝ)⁻¹) ^ m := by
    intro m hm
    have hB : 0 ≤ D * ((p : ℝ)⁻¹) ^ m := by positivity
    refine hS ι μ s s'' k C₀ x _ hB (fun y₀ g hg => ?_) f hf
    obtain ⟨g', hg'⟩ := SLc_ind s s'' k C₀ m y₀ x
    have a1 := h1 ι μ Ψ s s'' k C₀ hD hT y₀ m x g g' hg hg'
    have a2 := hC m hm y₀ x g' hg'
    have a3 : ‖μ g'‖ ≤ max C 0 * (p : ℝ) ^ (m + k) :=
      a2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have e : (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * (max C 0 * (p : ℝ) ^ (m + k)) =
        D * ((p : ℝ)⁻¹) ^ m := by
      have : (2 * (m : ℤ)) = ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast, hDdef, inv_pow, pow_add, pow_add, pow_succ]
      have hm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ hp0.ne'
      field_simp
    calc ‖μ g‖ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * ‖μ g'‖ := a1
      _ ≤ (p : ℝ) * (p : ℝ) ^ (-(2 * (m : ℤ))) * (max C 0 * (p : ℝ) ^ (m + k)) := by
        gcongr
      _ = _ := e
  have ht : Tendsto (fun m : ℕ => D * ((p : ℝ)⁻¹) ^ m) atTop (𝓝 (D * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).const_mul D
  have hle : ‖μ f‖ ≤ D * 0 :=
    ge_of_tendsto ht (eventually_atTop.2 ⟨m₀, key⟩)
  rw [mul_zero] at hle
  exact norm_le_zero_iff.1 hle

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
