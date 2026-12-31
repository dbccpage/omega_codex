import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.ArchimedeanGroup
open Set Filter Topology MeasureTheory
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open SymplecticTransfer LocalHarmonicAnalysis.StrongMultiplicityOne₂
variable {G G2 X T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group G2] [TopologicalSpace G2]
  [IsTopologicalGroup G2] [LocallyCompactSpace G2] [T2Space G2] [SecondCountableTopology G2]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
variable (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure] (e : T × X ≃ₜ* G × G2)
theorem archimedean_convolution_eq_integral {p : G × G2 →* X} (hp : ∀ z, p (e z) = z.2) {J : Subgroup G2} (Jo : IsOpen (J : Set G2))
    (Jc : IsCompact (J : Set G2)) : ∃ (l : Measure T) (d : ℂ), l.IsHaarMeasure ∧ ∀ a : G → ℂ, Cc a → ∀ F : X → ℂ,
      Continuous F → (∀ k ∈ J, ∀ y, F (y * p (1, k)) = F y) →
      ∫ g, a g * F (p (g, 1)) ∂ν = ∫ y, (d * ∫ t, a (e (t, y)).1 * (J : Set G2).indicator 1 (e (t, y)).2 ∂l) * F y ∂μ := by
  borelize G2
  let l : Measure T := Measure.haar
  let ν' : Measure G2 := Measure.haar
  have : ((l.prod μ).map e).IsHaarMeasure := e.isHaarMeasure_map _
  obtain ⟨c, c0, h⟩ := haar_eq_smul (ν.prod ν') ((l.prod μ).map e)
  have j0 : ν'.real J ≠ 0 := (ENNReal.toReal_pos (Jo.measure_pos ν' ⟨1, J.one_mem⟩).ne' Jc.measure_lt_top.ne).ne'
  have pc : Continuous p := (continuous_snd.comp e.symm.continuous).congr fun z =>
    (hp _).symm.trans (congrArg p (e.apply_symm_apply z))
  refine ⟨l, (c : ℝ) / ν'.real J, inferInstance, fun a ha F hF hJ => ?_⟩
  let α : G × G2 → ℂ := fun z => a z.1 * (J : Set G2).indicator 1 z.2
  have s : ∀ z, α z ≠ 0 → z ∈ tsupport a ×ˢ (J : Set G2) := fun z h =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul h), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)⟩
  have ac : Cc α := ⟨(ha.1.comp continuous_fst).mul ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩
    continuous_const).comp continuous_snd), HasCompactSupport.intro (ha.2.prod Jc) fun z hz => by_contra fun c => hz (s z c)⟩
  have i1 : ∫ z, α z * F (p z) ∂ν.prod ν' = (ν'.real J : ℂ) * ∫ g, a g * F (p (g, 1)) ∂ν := by
    rw [integral_prod (fun z => α z * F (p z)) ((ac.1.mul (hF.comp pc)).integrable_of_hasCompactSupport ac.2.mul_right),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : ∀ k, α (g, k) * F (p (g, k)) = (J : Set G2).indicator (fun _ => a g * F (p (g, 1))) k := fun k => by
      by_cases hk : k ∈ J
      · rw [show (g, k) = (g, 1) * (1, k) by simp, map_mul, hJ k hk]; simp [α, hk]
      · simp [α, hk]
    simp only [this]
    rw [integral_indicator_const _ Jo.measurableSet, Complex.real_smul]
  rw [h, integral_smul_nnreal_measure, show ∫ z, α z * F (p z) ∂(l.prod μ).map e = _ from
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map _] at i1
  have i2 : Integrable (fun w : T × X => α (e w) * F (p (e w))) (l.prod μ) :=
    ((ac.1.comp e.continuous).mul (hF.comp (pc.comp e.continuous))).integrable_of_hasCompactSupport
      (ac.2.comp_homeomorph e.toHomeomorph).mul_right
  change c • ∫ x, α (e x) * F (p (e x)) ∂l.prod μ = _ at i1
  rw [integral_prod_symm _ i2] at i1
  simp only [hp] at i1
  simp only [integral_mul_const] at i1
  have j0' : (ν'.real J : ℂ) ≠ 0 := by exact_mod_cast j0
  rw [NNReal.smul_def, Complex.real_smul] at i1
  have e2 : ∫ g, a g * F (p (g, 1)) ∂ν = (ν'.real J : ℂ)⁻¹ * (((c : ℝ) : ℂ) * ∫ y, (∫ t, α (e (t, y)) ∂l) * F y ∂μ) := by
    rw [i1, inv_mul_cancel_left₀ j0']
  rw [e2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [α]; push_cast; ring
end RankinSelbergTheory.S1
