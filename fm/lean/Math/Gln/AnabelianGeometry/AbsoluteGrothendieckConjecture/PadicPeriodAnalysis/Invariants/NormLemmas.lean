import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem gauss_nonneg₂ (f : S.PS) : 0 ≤ S.gauss f :=
  MvPowerSeries.gaussNorm_nonneg _ _ f (fun a => norm_nonneg a)

theorem gauss_zero₂ : S.gauss 0 = 0 :=
  MvPowerSeries.gaussNorm_zero _ _ norm_zero

theorem hasGaussNorm_rad_of_mem_restricted {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    MvPowerSeries.HasGaussNorm (fun x : Cp => ‖x‖) S.rad f :=
  Filter.Tendsto.bddAbove_range_of_cofinite (Subring.mem_inf.1 hf).1

theorem rad_nonneg₂ : 0 ≤ S.rad := fun i => (aedeca_rad_pos S i).le

theorem gauss_add_le_max {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hg : g ∈ S.PolydiscTateAlgebra ⊤) :
    S.gauss (f + g) ≤ max (S.gauss f) (S.gauss g) :=
  MvPowerSeries.gaussNorm_add_le_max _ _ f g (rad_nonneg₂ S) (fun a => norm_nonneg a)
    IsUltrametricDist.isNonarchimedean_norm (hasGaussNorm_rad_of_mem_restricted S hf) (hasGaussNorm_rad_of_mem_restricted S hg)

theorem gauss_mul_le₂ {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hg : g ∈ S.PolydiscTateAlgebra ⊤) :
    S.gauss (f * g) ≤ S.gauss f * S.gauss g :=
  MvPowerSeries.gaussNorm_mul_le _ _ f g (rad_nonneg₂ S) (fun a => norm_nonneg a)
    (fun a b => norm_mul_le a b) IsUltrametricDist.isNonarchimedean_norm norm_zero
    (hasGaussNorm_rad_of_mem_restricted S hf) (hasGaussNorm_rad_of_mem_restricted S hg)

theorem gauss_neg (f : S.PS) : S.gauss (-f) = S.gauss f :=
  MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) f

theorem sum_mem_restricted_and_gauss_le {ι : Type*} (s : Finset ι) (f : ι → S.PS) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, f i ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (f i) ≤ M) :
    (∑ i ∈ s, f i) ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_mem _, (gauss_zero₂ S).le.trans hM⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨add_mem h1.1 h2.1, (gauss_add_le_max S h1.1 h2.1).trans (max_le h1.2 h2.2)⟩

theorem C_mem_restricted_top (c : Cp) : (C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C S.rad c, fun _ => Subfield.mem_top _⟩

theorem gauss_C_mul₂ (c : Cp) (f : S.PS) : S.gauss (C c * f) = ‖c‖ * S.gauss f := by
  simp only [W4Base.gauss, MvPowerSeries.gaussNorm, MvPowerSeries.coeff_C_mul, norm_mul]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  simp_rw [mul_assoc]

theorem gauss_one_le : S.gauss 1 ≤ 1 := by
  classical
  rw [W4Base.gauss, MvPowerSeries.gaussNorm]
  refine Real.iSup_le (fun t => ?_) zero_le_one
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem tateToGaussCompletion_le (x : ℤ_[p]) : ‖S.ι x‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ (fun n => ?_)
  · exact isClosed_le (continuous_norm.comp S.ι_cont) continuous_const
  · rw [map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one Cp n

theorem tateToGaussCompletion_unit (u : ℤ_[p]ˣ) : ‖S.ι (u : ℤ_[p])‖ = 1 := by
  have h1 := tateToGaussCompletion_le S (u : ℤ_[p])
  have h2 := tateToGaussCompletion_le S ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have h3 : ‖S.ι (u : ℤ_[p])‖ * ‖S.ι ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (S.ι (u : ℤ_[p])), norm_nonneg (S.ι ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))]

include S in
theorem continuous_galois_action (σ : G) : Continuous fun y : Cp => σ • y := by
  refine Isometry.continuous (Isometry.of_dist_eq fun y z => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, S.isom]

theorem smul_iota₂ (σ : G) (x : ℤ_[p]) : σ • S.ι x = S.ι x := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ (fun n => ?_)
  · exact isClosed_eq ((continuous_galois_action S σ).comp S.ι_cont) S.ι_cont
  · rw [map_natCast]
    exact map_natCast (MulSemiringAction.toRingHom G Cp σ) n

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
