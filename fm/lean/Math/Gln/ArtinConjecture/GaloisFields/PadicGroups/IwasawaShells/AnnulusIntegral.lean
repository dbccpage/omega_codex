import Gln.ArtinConjecture.GaloisFields.PadicGroups.IwasawaShells.UnitCircleIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegrals
variable {x : LF}

local instance bKE : BorelSpace x.K := ⟨rfl⟩

def UniformizerPowerShell (D : Ms x) (a : ℤ) : Set x.K := {θ | ‖θ‖ = ‖(D.ϖ ^ a).val‖}

theorem Sh_meas (D : Ms x) (a : ℤ) : MeasurableSet (UniformizerPowerShell D a) :=
  (isClosed_eq continuous_norm continuous_const).measurableSet

theorem uniformizer_zpow_ne_zero (D : Ms x) (a : ℤ) : (D.ϖ ^ a).val ≠ 0 := Units.ne_zero _

theorem Sh_disj (D : Ms x) : Pairwise (Function.onFun Disjoint (UniformizerPowerShell D)) := fun a b hab =>
  Set.disjoint_left.2 fun θ h1 h2 => hab (by
    have e : ‖(D.ϖ ^ a).val‖ = ‖(D.ϖ ^ b).val‖ := h1.symm.trans h2
    rw [ArtinGaloisProofs.SplitUnramifiedVector.nzp, ArtinGaloisProofs.SplitUnramifiedVector.nzp] at e
    have q1 := ArtinGaloisProofs.SplitUnramifiedVector.q1 x
    have := zpow_right_injective₀ (by linarith : (0 : ℝ) < x.q) q1.ne' e
    omega)

theorem dx0 (D : Ms x) : D.dx {(0 : x.K)} = 0 := by
  have := D.haar
  exact measure_singleton 0

theorem Sh_null (D : Ms x) : D.dx (⋃ a, UniformizerPowerShell D a)ᶜ = 0 := by
  refine measure_mono_null (t := {(0 : x.K)}) (fun θ hθ => ?_) (dx0 D)
  by_contra h0
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.SplitUnramifiedVector.exists_norm_eq_zpow₂ (x := x) h0
  refine hθ (Set.mem_iUnion.2 ⟨-k, ?_⟩)
  show ‖θ‖ = _
  rw [ArtinGaloisProofs.SplitUnramifiedVector.nzp, neg_neg, hk]

theorem mem_Sh (D : Ms x) (a : ℤ) (y : x.K) : (D.ϖ ^ a).val * y ∈ UniformizerPowerShell D a ↔ y ∈ UnitNormCircle x := by
  show ‖(D.ϖ ^ a).val * y‖ = _ ↔ ‖y‖ = 1
  rw [norm_mul]
  have h : ‖(D.ϖ ^ a).val‖ ≠ 0 := norm_ne_zero_iff.2 (uniformizer_zpow_ne_zero D a)
  constructor
  · intro e; exact (mul_right_eq_self₀.1 e).resolve_right h
  · intro e; rw [e, mul_one]

theorem lintegral_shell_eq_lintegral_unitNormCircle (D : Ms x) (g : x.K → ℝ≥0∞) (a : ℤ) :
    ∫⁻ θ in UniformizerPowerShell D a, g θ * ‖θ‖ₑ⁻¹ ∂D.dx = ∫⁻ y in UnitNormCircle x, g ((D.ϖ ^ a).val * y) ∂D.dx := by
  set c := (D.ϖ ^ a).val with hcdef
  have hc : c ≠ 0 := uniformizer_zpow_ne_zero D a
  have me := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have key : ∫⁻ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ‖θ‖ₑ⁻¹) (c * y) ∂D.dx =
      ‖c‖ₑ⁻¹ * ∫⁻ θ, (UniformizerPowerShell D a).indicator (fun θ => g θ * ‖θ‖ₑ⁻¹) θ ∂D.dx := by
    calc _ = ∫⁻ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ‖θ‖ₑ⁻¹) y ∂(D.dx.map (Homeomorph.mulLeft₀ c hc)) :=
          (me.lintegral_map _).symm
      _ = ∫⁻ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ‖θ‖ₑ⁻¹) y ∂(D.dx.map fun y => c * y) := rfl
      _ = _ := by rw [map_mul_left_dx_eq_smul D hc, lintegral_smul_measure, smul_eq_mul]
  have e : ∀ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ‖θ‖ₑ⁻¹) (c * y) =
      (UnitNormCircle x).indicator (fun y => g (c * y) * ‖c‖ₑ⁻¹) y := fun y => by
    by_cases hy : y ∈ UnitNormCircle x
    · have hy' : ‖y‖ₑ = 1 := by
        have : ‖y‖ = 1 := hy
        rw [← ofReal_norm, this, ENNReal.ofReal_one]
      rw [Set.indicator_of_mem ((mem_Sh D a y).2 hy), Set.indicator_of_mem hy, enorm_mul, hy', mul_one]
    · rw [Set.indicator_of_notMem (fun h => hy ((mem_Sh D a y).1 h)), Set.indicator_of_notMem hy]
  simp only [e] at key
  rw [lintegral_indicator measurableSet_Us, lintegral_indicator (Sh_meas D a)] at key
  have h1 : ‖c‖ₑ⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 enorm_ne_top
  have h2 : ‖c‖ₑ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (enorm_ne_zero.2 hc)
  rw [lintegral_mul_const' _ _ h2, mul_comm] at key
  exact ((ENNReal.mul_right_inj h1 h2).1 key).symm

theorem integral_shell_eq_integral_unitNormCircle (D : Ms x) (g : x.K → ℂ) (a : ℤ) :
    ∫ θ in UniformizerPowerShell D a, g θ * ((‖θ‖⁻¹ : ℝ) : ℂ) ∂D.dx = ∫ y in UnitNormCircle x, g ((D.ϖ ^ a).val * y) ∂D.dx := by
  set c := (D.ϖ ^ a).val with hcdef
  have hc : c ≠ 0 := uniformizer_zpow_ne_zero D a
  have me := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have key : ∫ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ((‖θ‖⁻¹ : ℝ) : ℂ)) (c * y) ∂D.dx =
      (‖c‖ₑ⁻¹).toReal • ∫ θ, (UniformizerPowerShell D a).indicator (fun θ => g θ * ((‖θ‖⁻¹ : ℝ) : ℂ)) θ ∂D.dx := by
    calc _ = ∫ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ((‖θ‖⁻¹ : ℝ) : ℂ)) y ∂(D.dx.map (Homeomorph.mulLeft₀ c hc)) :=
          (me.integral_map _).symm
      _ = ∫ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ((‖θ‖⁻¹ : ℝ) : ℂ)) y ∂(D.dx.map fun y => c * y) := rfl
      _ = _ := by rw [map_mul_left_dx_eq_smul D hc, integral_smul_measure]
  have e : ∀ y, (UniformizerPowerShell D a).indicator (fun θ => g θ * ((‖θ‖⁻¹ : ℝ) : ℂ)) (c * y) =
      (UnitNormCircle x).indicator (fun y => g (c * y) * ((‖c‖⁻¹ : ℝ) : ℂ)) y := fun y => by
    by_cases hy : y ∈ UnitNormCircle x
    · have hy' : ‖y‖ = 1 := hy
      rw [Set.indicator_of_mem ((mem_Sh D a y).2 hy), Set.indicator_of_mem hy, norm_mul, hy', mul_one]
    · rw [Set.indicator_of_notMem (fun h => hy ((mem_Sh D a y).1 h)), Set.indicator_of_notMem hy]
  simp only [e] at key
  rw [integral_indicator measurableSet_Us, integral_indicator (Sh_meas D a), integral_mul_const] at key
  have hr : (‖c‖ₑ⁻¹).toReal = ‖c‖⁻¹ := by rw [ENNReal.toReal_inv, toReal_enorm]
  rw [hr, Complex.real_smul, mul_comm] at key
  have h0 : ((‖c‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.2 hc)
  exact (mul_left_cancel₀ h0 key).symm

end ArtinGaloisProofs.ShellIntegrals
