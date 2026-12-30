import Mathlib.Probability.ProductMeasure
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.MeasureTheory.Integral.Pi
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
theorem int_prod_fin {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (hμ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (hμ i)] (Ω : ι → Type) [∀ i, MeasurableSpace (Ω i)] (ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (ν i)] (p : ∀ i, Ω i → X i) (hp : ∀ i, Measurable (p i))
    (hmap : ∀ i, (ν i).map (p i) = hμ i) (T : Finset ι) (f : ∀ i, X i → ℂ) (F : (∀ i, X i) → ℂ)
    (hF : Measurable F) (hFx : ∀ x, F x = ∏ i ∈ T, f i (x i)) (x0 : ∀ i, X i) :
    ∫ x, F x ∂Measure.infinitePi hμ = ∏ i ∈ T, ∫ o, f i (p i o) ∂ν i := by
  classical
  let G : (∀ i : T, X i) → ℂ := fun y => ∏ i : T, f i (y i)
  let ext : (∀ i : T, X i) → ∀ i, X i := fun y i => if h : i ∈ T then y ⟨i, h⟩ else x0 i
  have hext : Measurable ext := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ T
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have hGF : G = F ∘ ext := by
    funext y
    simp only [Function.comp, hFx, G, ext]
    rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dif_pos i.2]
  have hG : Measurable G := by rw [hGF]; exact hF.comp hext
  have hFG : F = G ∘ T.restrict := by
    funext x
    simp only [Function.comp, hFx, G, Finset.restrict]
    rw [← Finset.prod_coe_sort T]
  have hsf : ∀ i : T, SigmaFinite ((ν i).map (p i)) := fun i => by rw [hmap]; infer_instance
  calc ∫ x, F x ∂Measure.infinitePi hμ = ∫ x, G (T.restrict x) ∂Measure.infinitePi hμ := by rw [hFG]; rfl
    _ = ∫ y, G y ∂(Measure.infinitePi hμ).map T.restrict :=
        (integral_map (Finset.measurable_restrict T).aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ y, G y ∂Measure.pi fun i : T => hμ i := by rw [Measure.infinitePi_map_restrict]
    _ = ∫ y, G y ∂Measure.pi fun i : T => (ν i).map (p i) := by simp only [hmap]
    _ = ∫ y, G y ∂(Measure.pi fun i : T => ν i).map (fun (o : ∀ i : T, Ω i) (i : T) => p i (o i)) := by
        rw [Measure.pi_map_pi (μ := fun i : T => ν i) (f := fun i : T => p i) (fun i => (hp i).aemeasurable)]
    _ = ∫ o, G (fun (i : T) => p i (o i)) ∂Measure.pi fun i : T => ν i := by
        refine integral_map ?_ hG.aestronglyMeasurable
        exact (CompatibilityTheory.measurable_pi_lambda _ fun (i : T) => (hp i).comp (measurable_pi_apply i)).aemeasurable
    _ = ∏ i : T, ∫ o, f i (p i o) ∂ν i := by
        simp only [G]
        exact integral_fintype_prod_eq_prod (fun (i : T) (o : Ω i) => f i (p i o))
    _ = ∏ i ∈ T, ∫ o, f i (p i o) ∂ν i := Finset.prod_coe_sort T fun i => ∫ o, f i (p i o) ∂ν i
end ArtinGaloisProofs.LocalOrbitalIntegrals
