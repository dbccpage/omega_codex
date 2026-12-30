import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ConverseTheoremPreliminaries

theorem fubini_integral_div_character_eq_mul {X G : Type} [MeasurableSpace X] [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G]
    (m : Measure X) [SFinite m] (ν : Measure G) [SFinite ν] [ν.IsMulLeftInvariant]
    (f : X → ℂ) (δ : X → G) (hδ : Measurable δ) (κ c : G → ℂ) (hc : ∀ a b, c (a * b) = c a * c b)
    (hc0 : ∀ a, c a ≠ 0)
    (hf : Integrable (fun y => f y * c (δ y)) m) (hκ : Integrable (fun a => κ a / c a) ν) :
    ∫ a, (∫ y, f y * κ (a * δ y) ∂m) / c a ∂ν = (∫ a, κ a / c a ∂ν) * ∫ y, f y * c (δ y) ∂m := by
  have hT : MeasurePreserving (fun p : X × G => (p.1, δ p.1 * p.2)) (m.prod ν) (m.prod ν) :=
    (MeasurePreserving.id m).skew_product (g := fun y a => δ y * a)
      ((hδ.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall fun y => map_mul_left_eq_self ν (δ y))
  have hG0 : Integrable (fun p : X × G => (f p.1 * c (δ p.1)) * (κ p.2 / c p.2)) (m.prod ν) :=
    Integrable.mul_prod hf hκ
  have hF : Integrable (Function.uncurry fun (y : X) (a : G) => f y * κ (a * δ y) / c a) (m.prod ν) := by
    have := (hT.integrable_comp hG0.aestronglyMeasurable).mpr hG0
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    have h1 := hc0 p.2
    have h2 := hc0 (δ p.1)
    simp only [Function.comp, Function.uncurry]
    rw [hc, mul_comm p.2]
    field_simp
  calc ∫ a, (∫ y, f y * κ (a * δ y) ∂m) / c a ∂ν
      = ∫ a, (∫ y, f y * κ (a * δ y) / c a ∂m) ∂ν := by
        congr 1; funext a; rw [integral_div]
    _ = ∫ y, (∫ a, f y * κ (a * δ y) / c a ∂ν) ∂m := (integral_integral_swap hF).symm
    _ = ∫ y, (f y * c (δ y)) * (∫ a, κ a / c a ∂ν) ∂m := by
        congr 1; funext y
        have := integral_mul_left_eq_self (μ := ν) (fun a => κ a / c a) (δ y)
        rw [← this, ← integral_const_mul]
        congr 1; funext a
        have h1 := hc0 a
        have h2 := hc0 (δ y)
        rw [hc, mul_comm a]
        field_simp
    _ = _ := by rw [integral_mul_const, mul_comm]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def dl (D : Mx n 𝕜 → 𝕜) (y : Mx n 𝕜) : 𝕜ˣ := if h : D y = 0 then 1 else Units.mk0 (D y) h

theorem measurable_unitLift [MeasurableSpace 𝕜] [BorelSpace 𝕜] [BorelSpace 𝕜ˣ] (D : Mx n 𝕜 → 𝕜) (hD : Measurable D) :
    Measurable (dl D) := by
  have he : MeasurableEmbedding (Units.val : 𝕜ˣ → 𝕜) := Units.isOpenEmbedding_val.measurableEmbedding
  rw [← he.measurable_comp_iff]
  have : (Units.val ∘ dl D) = fun y => if D y = 0 then 1 else D y := by
    funext y
    by_cases h : D y = 0 <;> simp [dl, h]
  rw [this]
  exact Measurable.ite (hD (measurableSet_singleton 0)) measurable_const hD

theorem unitLift_eq_of_isUnit (D : Mx n 𝕜 → 𝕜) (δ : GL (Fin n) 𝕜 → 𝕜ˣ) (hDδ : ∀ y (h : IsUnit (of y)), (δ h.unit).val = D y)
    (y : Mx n 𝕜) (h : IsUnit (of y)) : dl D y = δ h.unit := by
  have h0 : D y ≠ 0 := by rw [← hDδ y h]; exact (δ h.unit).ne_zero
  apply Units.ext
  simp [dl, h0, hDδ y h]

theorem ex0_mul_div_md_det_pow (D : Mx n 𝕜 → 𝕜) (δ : GL (Fin n) 𝕜 → 𝕜ˣ) (hDδ : ∀ y (h : IsUnit (of y)), (δ h.unit).val = D y)
    (P : GL (Fin n) 𝕜 → ℂ) (g : 𝕜ˣ → ℂ) (y : Mx n 𝕜) :
    ex0 (fun y => P y * g (δ y)) y / md (of y).det ^ n = ex0 P y / md (of y).det ^ n * g (dl D y) := by
  by_cases h : IsUnit (of y)
  · simp only [ex0, dif_pos h]
    rw [unitLift_eq_of_isUnit D δ hDδ y h]
    ring
  · simp [ex0, h]

theorem fubini_kernel_torus_group [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ]
    (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure]
    (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
    (P : GL (Fin n) 𝕜 → ℂ) (δ : GL (Fin n) 𝕜 → 𝕜ˣ) (D : Mx n 𝕜 → 𝕜) (hD : Measurable D)
    (hDδ : ∀ y (h : IsUnit (of y)), (δ h.unit).val = D y)
    (κ c : 𝕜ˣ → ℂ) (hc : ∀ a b, c (a * b) = c a * c b) (hc0 : ∀ a, c a ≠ 0)
    (hP : IGc μ fun y => P y * c (δ y)) (hκ : IUc μ fun a => κ a / c a) :
    UnitsIntegral μ (fun a => GeneralLinearIntegral μ (fun y => P y * κ (a * δ y)) / c a)
      = UnitsIntegral μ (fun a => κ a / c a) * GeneralLinearIntegral μ (fun y => P y * c (δ y)) := by
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have := GeneralLinearForms.Proofs₂.MellinTransformFubini.sf ν
  have := GeneralLinearForms.Proofs₂.MellinTransformFubini.mm (𝕜 := 𝕜)
  have h := fubini_integral_div_character_eq_mul (muM μ n n) ν (fun y => ex0 P y / md (of y).det ^ n) (dl D) (measurable_unitLift D hD) κ c hc hc0
    (by
      have : Integrable _ _ := hP
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      exact ex0_mul_div_md_det_pow D δ hDδ P c y)
    ((hν _).1.mp hκ)
  rw [(hν _).2, (hν _).2]
  have e1 : ∀ g : 𝕜ˣ → ℂ, GeneralLinearIntegral μ (fun y => P y * g (δ y))
      = ∫ y, ex0 P y / md (of y).det ^ n * g (dl D y) ∂muM μ n n := by
    intro g
    unfold GeneralLinearIntegral
    congr 1
    funext y
    exact ex0_mul_div_md_det_pow D δ hDδ P g y
  rw [e1 c, ← h]
  congr 1
  funext a
  rw [e1 fun t => κ (a * t)]

end GeneralLinearForms.Proofs₂.LocalZetaEquation
