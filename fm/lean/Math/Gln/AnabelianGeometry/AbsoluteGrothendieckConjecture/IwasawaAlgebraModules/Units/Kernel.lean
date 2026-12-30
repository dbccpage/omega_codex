import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.IwasawaAlgebraUnits
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.IwasawaAlgebraModules
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def uni_ker {h n j m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π) :
    Ideal (padicIntMvPowerSeries p h) where
  carrier := {f | π f = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := map_zero π
  smul_mem' := by
    intro c f hf
    obtain ⟨e, he⟩ := (hπ.2.1 f).1 hf
    refine (hπ.2.1 _).2 ⟨e, ?_⟩
    rw [smul_eq_mul, ← mul_smul_comm]
    exact Ideal.mul_mem_left _ c he

theorem uni_mem_ker {h n j m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π)
    (f : padicIntMvPowerSeries p h) : f ∈ uni_ker p π hπ ↔ π f = 0 := Iff.rfl

theorem uni_pow_le {h n j m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π) :
    OmegaIdeal p h n ^ j ≤ uni_ker p π hπ := fun f hf =>
  (hπ.2.1 f).2 ⟨0, by rw [pow_zero, one_smul]; exact hf⟩

theorem uni_cc {h n : ℕ} (f : padicIntMvPowerSeries p h) (hf : f ∈ OmegaIdeal p h n) : constantCoeff f = 0 := by
  have hle : OmegaIdeal p h n ≤ RingHom.ker (constantCoeff (σ := Fin h) (R := ℤ_[p])) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simp [om]
  exact hle hf

theorem uni_unit {h n : ℕ} (f : padicIntMvPowerSeries p h) (hf : f - 1 ∈ OmegaIdeal p h n) : IsUnit f := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have h1 := uni_cc p (f - 1) hf
  rw [map_sub, map_one, sub_eq_zero] at h1
  rw [h1]
  exact isUnit_one

theorem uni_cont {X : Type} [TopologicalSpace X] {h n j m : ℕ}
    (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π) (F : X → padicIntMvPowerSeries p h)
    (hF : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (F v)) (a : Fin m) :
    Continuous fun v => π (F v) a := by
  refine continuous_iff_continuousAt.mpr fun v0 => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨k', hk'⟩ := hπ.2.2 k
  have hopen := (hF k').isOpen_fiber (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k') (F v0))
  filter_upwards [hopen.mem_nhds rfl] with v hv
  have hmem : F v - F v0 ∈ padicSeriesMaximalIdeal p h ^ k' := Ideal.Quotient.eq.mp hv
  have hd := hk' _ hmem a
  rw [map_sub, Pi.sub_apply] at hd
  rw [dist_eq_norm]
  calc ‖π (F v) a - π (F v0) a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr hd)
    _ < ε := hk
end
end AbsoluteGrothendieck.IwasawaAlgebraModules.IwasawaAlgebraUnits
