import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.EmbeddingContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassPreservationContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.RealClassPreservation (int_par bd_par)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_place_embedding commute_place_embedding)

section pure
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]

theorem l1c {b : H → ℂ} (hb : Continuous b) (hs : HasCompactSupport b) :
    Tendsto (fun y => ∫ h, ‖b (y⁻¹ * h) - b h‖ ∂ν) (𝓝 1) (𝓝 0) := by
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : H)
  have hS : IsCompact (U * tsupport b) := hU.mul hs
  have hf : Continuous (Function.uncurry fun (y h : H) => ‖b (y⁻¹ * h) - b h‖) :=
    ((hb.comp (continuous_fst.inv.mul continuous_snd)).sub (hb.comp continuous_snd)).norm
  have hc := (continuous_parametric_integral_of_continuous (μ := ν) hf hS).tendsto 1
  simp only [inv_one, one_mul, sub_self, norm_zero, integral_zero] at hc
  refine hc.congr' ?_
  filter_upwards [hU1] with y hy
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => ?_
  have h1 : b h = 0 := image_eq_zero_of_notMem_tsupport fun h' => hh ⟨1, mem_of_mem_nhds hU1, h, h', one_mul h⟩
  have h2 : b (y⁻¹ * h) = 0 := image_eq_zero_of_notMem_tsupport fun h' => hh ⟨y, hy, _, h', mul_inv_cancel_left y h⟩
  rw [h1, h2, sub_zero, norm_zero]

theorem norm_integral_translate_sub_le {b : H → ℂ} (hb : Continuous b) (hs : HasCompactSupport b) {W : H → ℂ} (hW : Continuous W) {C : ℝ} (hC : ∀ h, ‖W h‖ ≤ C) (y : H) :
    ‖(∫ h, b h * W (y * h) ∂ν) - ∫ h, b h * W h ∂ν‖ ≤ (∫ h, ‖b (y⁻¹ * h) - b h‖ ∂ν) * C := by
  have hI : Integrable b ν := hb.integrable_of_hasCompactSupport hs
  have hI' : Integrable (fun h => b (y⁻¹ * h)) ν := hI.comp_mul_left y⁻¹
  have e : ∫ h, b h * W (y * h) ∂ν = ∫ h, b (y⁻¹ * h) * W h ∂ν := by
    rw [← integral_mul_left_eq_self (fun h => b (y⁻¹ * h) * W h) y]
    simp only [inv_mul_cancel_left]
  rw [e, ← integral_sub (int_par ν hI' hW hC) (int_par ν hI hW hC)]
  simp only [← sub_mul]
  exact bd_par ν (hI'.sub hI) hC
end pure

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def IsUniformlyContinuousAlongPlace (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (w : G k n → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 (1 : GL (Fin n) 𝕜), ∀ g, ‖w (g * jA A i y) - w g‖ ≤ ε

theorem uniform_continuity_list_prod (A : UniformInfinitePlaces k 𝕜 ι) (w : G k n → ℂ) (h : ∀ i, IsUniformlyContinuousAlongPlace A i w) (l : List ι) : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝓝 (1 : ι → GL (Fin n) 𝕜), ∀ g, ‖w (g * (l.map fun i => jA A i (x i)).prod) - w g‖ ≤ ε := by
  induction l with
  | nil => intro ε hε; exact Eventually.of_forall fun x g => by simp [hε.le]
  | cons i l ih =>
    intro ε hε
    have h1 := ((continuous_apply i).tendsto (1 : ι → GL (Fin n) 𝕜)).eventually (h i (ε / 2) (half_pos hε))
    filter_upwards [h1, ih (ε / 2) (half_pos hε)] with x hx hx' g
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    have := norm_add_le (w (g * jA A i (x i) * (l.map fun i => jA A i (x i)).prod) - w (g * jA A i (x i))) (w (g * jA A i (x i)) - w g)
    rw [sub_add_sub_cancel] at this
    linarith [hx' (g * jA A i (x i)), hx g]

end GeneralLinearForms.Proofs₂.ClassPreservationContinuity
