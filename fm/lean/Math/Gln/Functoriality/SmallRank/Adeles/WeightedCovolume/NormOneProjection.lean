import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
open scoped Topology ENNReal
open MeasureTheory Filter Set
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI G1 Γ1 tG pj res1 Cen Cusp adelicUnipotentRadical)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanDiagonalIntegration
open SymplecticTransfer hiding pj GA G1
open SimpleTraceFormula SimpleTraceFormula.CuspidalSpectrum
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {c : ℝ}
variable (S : Soft K n) (hc : 0 < c)
variable [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin n))}
  (hD : IsFundamentalDomain (Gam K n c) D μ) {μ1 : Measure (G1 K (Fin n))} [μ1.IsHaarMeasure] {D1 : Set (G1 K (Fin n))}
  (h1 : IsFundamentalDomain (Γ1 K (Fin n)) D1 μ1)
include S hc hD h1
theorem integral_comp_normOne_projection : ∃ k : NNReal, k ≠ 0 ∧ ∀ Ψ : G1 K (Fin n) → ℂ, Continuous Ψ → (∀ γ ∈ Γ1 K (Fin n), ∀ g, Ψ (γ * g) = Ψ g) →
    ∫ x in D, Ψ (pj x) ∂μ = (k : ℝ) • ∫ y in D1, Ψ y ∂μ1 := by
  obtain ⟨E, hE, h⟩ := LocalHarmonicAnalysis.exists_fd (Γ1 K (Fin n))
  have f := fd_strip (μ := μ) S hc hE h
  have ms : MeasurableSet (tG ⁻¹' Ico 0 c : Set (GA K (Fin n))) := AutomorphicRepresentationsGL.continuous_logNormDet.measurable measurableSet_Ico
  have mp : Measurable (pj : GA K (Fin n) → _) := AutomorphicRepresentationsGL.continuous_normOneProj.measurable
  let ν := (μ.restrict (tG ⁻¹' Ico 0 c)).map (pj : GA K (Fin n) → _)
  have ap : ∀ B, MeasurableSet B → ν B = μ (pj ⁻¹' B ∩ tG ⁻¹' Ico 0 c) := fun B hB => by
    rw [Measure.map_apply mp hB, Measure.restrict_apply (mp hB)]
  have : ν.IsMulLeftInvariant := ⟨fun g => Measure.ext fun B hB => by
    rw [Measure.map_apply (measurable_const_mul g) hB, ap _ hB, ap _ (measurable_const_mul g hB),
      ← measure_preimage_mul μ g.1 (pj ⁻¹' B ∩ _)]
    congr 1; ext x; simp [AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1]⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun Q hQ => by
    rw [ap _ hQ.measurableSet]
    have ct : Continuous fun q : ℝ × G1 K (Fin n) => scA (aI q.1) * q.2.1 :=
      (AutomorphicRepresentationsGL.continuous_adelicScalar.comp (AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
    exact lt_of_le_of_lt (measure_mono fun x hx => by exact ⟨(tG x, pj x), ⟨Ico_subset_Icc_self hx.2, hx.1⟩, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj x⟩)
      (((isCompact_Icc (a := 0) (b := c)).prod hQ).image ct).measure_lt_top⟩
  obtain ⟨k, hk⟩ : ∃ k : NNReal, ν = k • μ1 := ⟨_, Measure.isMulLeftInvariant_eq_smul ν μ1⟩
  have k0 : k ≠ 0 := by
    rintro rfl
    exact f.measure_ne_zero (NeZero.ne μ) (by rw [← ap _ hE, hk]; simp)
  refine ⟨k, k0, fun Ψ a b => ?_⟩
  have iv : ∀ (γ : Gam K n c) (x : GA K (Fin n)), Ψ (pj (γ • x)) = Ψ (pj x) := fun γ x => by
    obtain ⟨δ, m, e⟩ := of_gam S hc γ.2
    rw [show γ • x = γ.1 * x from rfl, e, proj_rational_mul_scalar_mul]
    exact b _ (rG δ).2 _
  rw [hD.setIntegral_eq f (f := fun x => Ψ (pj x)) iv, h1.setIntegral_eq (h μ1) (f := Ψ) fun y x => b _ y.2 x]
  have e2 : ∫ y in E, Ψ y ∂ν = ∫ x in pj ⁻¹' E ∩ tG ⁻¹' Ico 0 c, Ψ (pj x) ∂μ := by
    rw [setIntegral_map hE a.aestronglyMeasurable mp.aemeasurable, Measure.restrict_restrict (mp hE)]
  rw [← e2, hk, Measure.restrict_smul, integral_smul_nnreal_measure]
  rfl
end UnitaryTraceFormula.ArchimedeanDiagonalIntegration
