import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {ν : Measure H} [SFinite ν]
theorem eLpNorm_intervalIntegral_le_minkowski {u : ℝ → H → ℂ} (hu : Continuous (Function.uncurry u)) {t : ℝ} {B : ℝ≥0∞}
    (hB : ∀ s ∈ Set.uIoc 0 t, eLpNorm (u s) 2 ν ≤ B) :
    eLpNorm (fun g => ∫ s in (0 : ℝ)..t, u s g) 2 ν ≤ ENNReal.ofReal |t| * B := by
  have := WhittakerL2Bounds.cs (μ := ν) (ν := volume) (α := (Set.uIoc 0 t).indicator fun _ => 1)
    (aestronglyMeasurable_const.indicator measurableSet_uIoc) hu.measurable (B := B)
    fun s hs => hB s (by by_contra h; exact hs (Set.indicator_of_notMem h _))
  refine le_trans (eLpNorm_mono (hu.measurable.stronglyMeasurable.integral_prod_left.sub
    hu.measurable.stronglyMeasurable.integral_prod_left).aestronglyMeasurable fun g => le_of_eq ?_) (this.trans (le_of_eq ?_))
  · rw [intervalIntegral.norm_intervalIntegral_eq, ← integral_indicator measurableSet_uIoc]
    congr 2; ext s; by_cases h : s ∈ Set.uIoc 0 t <;> simp [h]
  · simp_rw [enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator measurableSet_uIoc]; simp
variable {y : ℝ → H} (hc : Continuous y) (ha : ∀ s t, y (s + t) = y s * y t)
def Der (y : ℝ → H) (ψ ψ' : H → ℂ) : Prop := ∀ g, HasDerivAt (fun t => ψ (g * y t)) (ψ' g) 0
include ha in
theorem Der.at {ψ ψ'} (h : Der y ψ ψ') (g s) : HasDerivAt (fun t => ψ (g * y t)) (ψ' (g * y s)) s := by
  have := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h (g * y s))
  simpa only [mul_assoc, ← ha, add_sub_cancel] using this
include ha in
theorem y0 : y 0 = 1 := by have := ha 0 0; rw [add_zero] at this; exact left_eq_mul.1 this
include hc ha in
theorem Der.fundamental_theorem_calculus_translate {ψ ψ'} (h : Der y ψ ψ') (c : Continuous ψ') (t) :
    rt (y t) ψ - ψ = fun g => ∫ s in (0 : ℝ)..t, ψ' (g * y s) := funext fun g => by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.at ha g s)
    ((c.comp (by fun_prop)).intervalIntegrable _ _), y0 ha, mul_one]; rfl
include hc ha in
theorem Der.l2 {ψ₀ ψ₁ ψ₂} (h : Der y ψ₀ ψ₁) (h' : Der y ψ₁ ψ₂) (c₁ : Continuous ψ₁) (c₂ : Continuous ψ₂)
    (hn : ∀ s, eLpNorm (rt (y s) ψ₂) 2 ν ≤ eLpNorm ψ₂ 2 ν) (t : ℝ) :
    eLpNorm (rt (y t) ψ₀ - ψ₀ - (t : ℂ) • ψ₁) 2 ν ≤
      ENNReal.ofReal |t| * (ENNReal.ofReal |t| * eLpNorm ψ₂ 2 ν) := by
  have e : rt (y t) ψ₀ - ψ₀ - (t : ℂ) • ψ₁ = fun g => ∫ s in (0 : ℝ)..t, (rt (y s) ψ₁ - ψ₁) g := by
    rw [h.fundamental_theorem_calculus_translate hc ha c₁]
    ext g
    simp only [Pi.sub_apply, rt]
    rw [intervalIntegral.integral_sub (f := fun s => ψ₁ (g * y s))
      ((c₁.comp (by fun_prop)).intervalIntegrable _ _) intervalIntegrable_const]
    simp
  rw [e]
  refine eLpNorm_intervalIntegral_le_minkowski (u := fun s => rt (y s) ψ₁ - ψ₁) ((c₁.comp (by fun_prop)).sub (c₁.comp continuous_snd))
    fun s hs => ?_
  rw [h'.fundamental_theorem_calculus_translate hc ha c₂]
  refine (eLpNorm_intervalIntegral_le_minkowski (u := fun s g => ψ₂ (g * y s)) (c₂.comp (by fun_prop)) fun s _ => hn s).trans ?_
  have : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hs)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal this) _
include hc ha in
theorem Der.lin {ψ₀ ψ₁ ψ₂} (h : Der y ψ₀ ψ₁) (h' : Der y ψ₁ ψ₂) (c₁ : Continuous ψ₁) (c₂ : Continuous ψ₂)
    (hn : ∀ s, eLpNorm (rt (y s) ψ₂) 2 ν ≤ eLpNorm ψ₂ 2 ν) (hf : eLpNorm ψ₂ 2 ν ≠ ⊤)
    {σ : Submodule ℂ (H → ℂ)} (hσ : IsRightInvariantSpace σ) (m₀ : ψ₀ ∈ σ) (m₁ : ψ₁ ∈ σ) (ℓ : (H → ℂ) →ₗ[ℂ] ℂ) {C : NNReal}
    (hℓ : ∀ ψ ∈ σ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 ν) : HasDerivAt (fun t => ℓ (rt (y t) ψ₀)) (ℓ ψ₁) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) (.of_bound (C * (eLpNorm ψ₂ 2 ν).toReal)
    (.of_forall fun t => ?_)) (isLittleO_pow_id one_lt_two)
  have a := (hℓ _ (σ.sub_mem (σ.sub_mem (hσ (y t) _ m₀) m₀) (σ.smul_mem (t : ℂ) m₁))).trans
    (mul_le_mul_right (h.l2 hc ha h' c₁ c₂ hn t) _)
  have b := ENNReal.toReal_mono (by finiteness) a
  have e : rt (y 0) ψ₀ = ψ₀ := by ext; simp [rt, y0 ha]
  simp only [map_sub, map_smul, toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg t),
    ENNReal.coe_toReal, smul_eq_mul] at b
  simp only [zero_add, e, Complex.real_smul, norm_pow, Real.norm_eq_abs]
  exact b.trans (le_of_eq (by ring))
end AutomorphicRepresentationsGL.CM
