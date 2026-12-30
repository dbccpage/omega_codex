import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
open MeasureTheory Filter
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K V L : Subgroup G}
theorem lc_of_K (Ko : IsOpen (K : Set G)) {X : Type} {Φ : G → X} (h : ∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) :
    IsLocallyConstant Φ :=
  (smooth_iff_exists_open_subgroup.2 ⟨K, Ko, fun j hj => funext fun g => h g j hj⟩).isLocallyConstant
theorem int_fin (Ko : IsOpen (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure] (h1 : μ K = 1) {f : G → ℂ}
    (fK : ∀ g, ∀ κ ∈ K, f (g * κ) = f g) (fc : HasCompactSupport f) : ∃ T : Finset G,
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (Φ : G → B),
      (∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) → ∫ g, f g • Φ g ∂μ = ∑ t ∈ T, f t • Φ t := by
  have cl : IsClosed (Function.support f) :=
    ((lc_of_K Ko fK).isClopen_fiber 0).isOpen.isClosed_compl
  have hJ : ∀ b ∈ Function.support f, ∀ j ∈ K, b * j ∈ Function.support f := fun b hb j hj => by
    rwa [Function.mem_support, fK b j hj]
  obtain ⟨T, a, b, c⟩ := exists_coset_reps Ko (fc.of_isClosed_subset cl subset_closure) hJ
  refine ⟨T, fun B _ _ _ Φ hΦ => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Function.support f)
    (fun x hx => by rw [Function.notMem_support.1 hx, zero_smul]),
    setIntegral_of_reps μ Ko (by simp [h1]) hJ a b c fun b _ j hj => by rw [fK b j hj, hΦ b j hj]]
  simp [Measure.real, h1]
theorem exists_mod (Vc : IsClosed (V : Set G)) (μV : Measure V) [μV.IsHaarMeasure] {y : G}
    (h : ∀ u, u ∈ V ↔ y * u * y⁻¹ ∈ V) : ∃ c : ℝ≥0, c ≠ 0 ∧
    (∀ E : Set G, MeasurableSet E → μV {υ | y * υ.1 * y⁻¹ ∈ E} = c * μV {υ | υ.1 ∈ E}) ∧
    ∀ f : G → ℂ, ∫ υ : V, f (y * υ * y⁻¹) ∂μV = c * ∫ υ : V, f υ ∂μV := by
  have := locallyCompactSpace_closed_subgroup Vc
  have : (μV.map (conjSubgroupEquiv₂ y h)).IsHaarMeasure := (conjSubgroupEquiv₂ y h).isHaarMeasure_map μV
  obtain ⟨c, hc, e⟩ := haar_eq_smul (μV.map (conjSubgroupEquiv₂ y h)) μV
  refine ⟨c, hc, fun E hE => ?_, fun f => ?_⟩
  · have := congrArg (fun m : Measure V => m {υ | υ.1 ∈ E}) e
    exact (Measure.map_apply (conjSubgroupEquiv₂ y h).continuous.measurable
      (hE.preimage measurable_subtype_coe)).symm.trans this
  · have := (conjSubgroupEquiv₂ y h).toHomeomorph.measurableEmbedding.integral_map (μ := μV) fun υ : V => f υ
    have e' : μV.map (conjSubgroupEquiv₂ y h).toHomeomorph = c • μV := e
    rw [e', integral_smul_nnreal_measure] at this
    exact this.symm
theorem sat_abs (Ko : IsOpen (K : Set G)) (Kc : IsCompact (K : Set G)) (Vc : IsClosed (V : Set G))
    (Lc : IsClosed (L : Set G)) (μ : Measure G) [μ.IsHaarMeasure] (h1 : μ K = 1) (μV : Measure V)
    [μV.IsHaarMeasure] (hV1 : μV {υ | υ.1 ∈ K} = 1)
    (hIw : ∀ g, ∃ υ ∈ V, ∃ y ∈ L, ∃ κ ∈ K, g = υ * y * κ)
    (hn : ∀ y ∈ L, ∀ υ ∈ V, y * υ * y⁻¹ ∈ V) (hK : ∀ υ ∈ V, ∀ y ∈ L, υ * y ∈ K → υ ∈ K ∧ y ∈ K)
    {J : Type} [Fintype J] (z : J → G) (hz : ∀ j, z j ∈ L) (f : J → G → ℂ)
    (fK : ∀ j g, ∀ κ ∈ K, f j (g * κ) = f j g) (fc : ∀ j, HasCompactSupport (f j)) (D : J → ℂ)
    (rel : ∀ y ∈ L, ∑ j, D j * ∫ u : V, f j (u * ((z j)⁻¹ * y)) ∂μV = 0) :
    ∃ κ : J → ℂ, (∀ j, κ j ≠ 0) ∧
      ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (Φ : G → B),
      (∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) → (∀ g, ∀ υ ∈ V, Φ (υ * g) = Φ g) →
      ∑ j, (D j * κ j) • ∫ g, f j g • Φ (z j * g) ∂μ = 0 := by
  have := locallyCompactSpace_closed_subgroup Lc
  have hn' : ∀ y : L, ∀ u, u ∈ V ↔ y.1⁻¹ * u * y.1⁻¹⁻¹ ∈ V := fun y u =>
    ⟨hn _ (inv_mem y.2) u, fun h => by simpa [mul_assoc] using hn _ y.2 _ h⟩
  choose δ δ0 δ1 δ2 using fun y : L => exists_mod Vc μV (hn' y)
  simp only [inv_inv] at δ1 δ2
  obtain ⟨_, hL1⟩ := normalizedHaar_spec_of_isCompact_isOpen (H := L) (B := {y | y.1 ∈ K})
    (Lc.isClosedEmbedding_subtypeVal.isCompact_preimage Kc) (Ko.preimage continuous_subtype_val)
    ⟨1, K.one_mem⟩
  let κ : J → ℂ := fun j => ((δ ⟨z j, hz j⟩ : ℝ) : ℂ)⁻¹
  have κ0 : ∀ j, ((δ ⟨z j, hz j⟩ : ℝ) : ℂ) ≠ 0 := fun j => by exact_mod_cast δ0 _
  refine ⟨κ, fun j => inv_ne_zero (κ0 j), fun B _ _ _ Φ ΦK ΦV => ?_⟩
  have fco : ∀ j, Continuous (f j) := fun j => (lc_of_K Ko (fK j)).continuous
  have fc' : ∀ j, HasCompactSupport fun g => f j ((z j)⁻¹ * g) := fun j =>
    (fc j).comp_homeomorph (Homeomorph.mulLeft (z j)⁻¹)
  let fs : G → ℂ := ∑ j, fun g => D j * κ j * f j ((z j)⁻¹ * g)
  have efs : ∀ g, fs g = ∑ j, D j * κ j * f j ((z j)⁻¹ * g) := fun g => Finset.sum_apply _ _ _
  have fsc : HasCompactSupport fs := HasCompactSupport.finset_sum fun j _ => (fc' j).mul_left
  have key := CellEstimates.MirabolicSeriesAndConstantTerms.heckeFormula G K V L Ko.measurableSet μ μV _ h1 hV1 hL1 hIw hn hK δ δ1 B fs Φ
    (fun g k hk => by simp only [efs, ← mul_assoc, fK _ _ k hk]) (by
      obtain ⟨T, -, h⟩ := cover_cosets Ko fsc
      exact ⟨T, fun g hg => h g (subset_closure hg)⟩) ΦK ΦV
  have z0 : ∀ y : L, ∫ υ : V, fs (υ * y) ∂μV = 0 := fun y => by
    simp only [efs]
    rw [integral_finsetSum, ← rel y y.2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have := δ2 ⟨z j, hz j⟩ fun g => f j (g * ((z j)⁻¹ * y))
      simp only [mul_assoc, mul_inv_cancel_left] at this
      rw [integral_const_mul, this, mul_assoc, inv_mul_cancel_left₀ (κ0 j)]
    · refine fun j _ => (Continuous.integrable_of_hasCompactSupport ?_ ?_).const_mul _
      · have := fco j; fun_prop
      · exact ((fc' j).comp_homeomorph (Homeomorph.mulRight y.1)).comp_isClosedEmbedding
          Vc.isClosedEmbedding_subtypeVal
  simp only [z0, mul_zero, zero_smul, integral_zero] at key
  rw [← key]
  simp only [efs, Finset.sum_smul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_smul]
    rw [integral_smul, integral_smul,
      ← integral_mul_left_eq_self (fun g => f j ((z j)⁻¹ * g) • Φ g) (z j)]
    simp
  · refine fun j _ => Continuous.integrable_of_hasCompactSupport ?_ (fc' j).mul_left.smul_right
    have := fco j
    have := (lc_of_K Ko ΦK).continuous
    fun_prop
end SymplecticTransfer.HeckeIntegralRelation
