import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.FibrewiseTransfer
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
set_option autoImplicit false
open MeasureTheory Function
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability

theorem shear_mp {ι K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup K] [MeasurableSpace K]
    [MeasurableAdd₂ K]
    (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant] (A : ι → Prop) [DecidablePred A]
    (s : (ι → K) → (ι → K)) (hs : Measurable s) (hA : ∀ x i, A i → s x i = 0)
    (hdep : ∀ x y, (∀ i, A i → x i = y i) → s x = s y) :
    MeasurePreserving (fun x => x + s x) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => K) A
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) A
  let ext : (∀ i : Subtype A, K) → (ι → K) := fun a i => if h : A i then a ⟨i, h⟩ else 0
  have hext : Measurable ext := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    by_cases h : A i
    · simp only [ext, h, dif_pos]; exact measurable_pi_apply _
    · simp only [ext, h, dif_neg, not_false_eq_true]; exact measurable_const
  let t : (∀ i : Subtype A, K) → (∀ i : {i // ¬ A i}, K) := fun a i => s (ext a) i.1
  have htm : Measurable t := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    exact (measurable_pi_apply _).comp (hs.comp hext)
  have hsk : MeasurePreserving (fun w : (∀ i : Subtype A, K) × (∀ i : {i // ¬ A i}, K) => (id w.1, t w.1 + w.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    have hgm : Measurable (uncurry fun (a : ∀ i : Subtype A, K) (b : ∀ i : {i // ¬ A i}, K) => t a + b) :=
      (htm.comp measurable_fst).add measurable_snd
    exact MeasurePreserving.skew_product (μc := Measure.pi fun _ : {i // ¬ A i} => μ)
      (μd := Measure.pi fun _ : {i // ¬ A i} => μ) (MeasurePreserving.id (Measure.pi fun _ : Subtype A => μ))
      hgm (Filter.Eventually.of_forall fun a =>
        (measurePreserving_add_left (Measure.pi fun _ : {i // ¬ A i} => μ) (t a)).map_eq)
  have hc := (he.symm e).comp (hsk.comp he)
  convert hc using 1
  funext x i
  have hx : s x = s (ext (fun i : Subtype A => x i.1)) := hdep _ _ fun i hi => by simp [ext, hi]
  simp only [Function.comp_apply, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, id,
    MeasurableEquiv.piEquivPiSubtypeProd_apply, t, Pi.add_apply]
  by_cases h : A i
  · simp only [h, dif_pos, hA x i h, add_zero]
  · simp only [h, dif_neg, not_false_eq_true, hx]
    exact add_comm _ _

end ArtinGaloisProofs.ColumnMoveIntegrability
