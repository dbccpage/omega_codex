import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.FiniteCoverIntegrability
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction

section Gen
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem map_prod_skew_right_eq_smul (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → β → β)
    (hf : Measurable (fun p : α × β => f p.1 p.2)) (c : ℝ≥0∞) (hc : ∀ a, ν.map (f a) = c • ν) :
    (μ.prod ν).map (fun p => (p.1, f p.1 p.2)) = c • μ.prod ν := by
  have h := (MeasurePreserving.id μ).skew_product (μd := c • ν) (g := f) hf (Filter.Eventually.of_forall hc)
  rw [← Measure.prod_smul_right]
  exact h.map_eq

theorem map_prod_skew_left_eq_smul (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : β → α → α)
    (hf : Measurable (fun p : β × α => f p.1 p.2)) (c : ℝ≥0∞) (hc : ∀ b, μ.map (f b) = c • μ) :
    (μ.prod ν).map (fun p => (f p.2 p.1, p.2)) = c • μ.prod ν := by
  have h1 := map_prod_skew_right_eq_smul ν μ f hf c hc
  have hs : Measurable (Prod.swap : α × β → β × α) := measurable_swap
  have hs' : Measurable (Prod.swap : β × α → α × β) := measurable_swap
  have hG : Measurable (fun p : β × α => (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  have e : (fun p : α × β => (f p.2 p.1, p.2)) = Prod.swap ∘ ((fun p : β × α => (p.1, f p.1 p.2)) ∘ Prod.swap) := by
    funext p; rfl
  rw [e, ← Measure.map_map hs' (hG.comp hs), ← Measure.map_map hG hs, Measure.prod_swap, h1, Measure.map_smul,
    Measure.prod_swap]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)

theorem prodMap_smul (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → α) (g : β → β)
    (hf : Measurable f) (hg : Measurable g) (a b : ℝ≥0∞) (ha : μ.map f = a • μ) (hb : ν.map g = b • ν) :
    (μ.prod ν).map (Prod.map f g) = (a * b) • μ.prod ν := by
  rw [← Measure.map_prod_map μ ν hf hg, ha, hb, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

end Gen

section K
variable {x : LocalCorrespondence.LF}

theorem pi_smul_const {ι : Type} [Fintype ι] (μ : Measure x.K) [SigmaFinite μ] (a : ℝ≥0∞) [SigmaFinite (a • μ)] :
    Measure.pi (fun _ : ι => a • μ) = (a ^ Fintype.card ι) • Measure.pi fun _ : ι => μ := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem affine_map {r : ℕ} (μ : Measure (Fin r → x.K)) [μ.IsAddHaarMeasure] (a : x.G r) (b : Fin r → x.K) :
    μ.map (fun y => y ᵥ* a.val + b) = ENNReal.ofReal ‖a.val.det‖⁻¹ • μ := by
  have h1 : (fun y : Fin r → x.K => y ᵥ* a.val + b) = (fun y => b + y) ∘ (fun y => y ᵥ* a.val) := by
    funext y; simp only [Function.comp, add_comm]
  have hv : Measurable (fun y : Fin r → x.K => y ᵥ* a.val) :=
    (Continuous.matrix_vecMul continuous_id continuous_const).measurable
  rw [h1, ← Measure.map_map (measurable_const_add b) hv, SymplecticTransfer.vec_map_vecMul, Measure.map_smul, map_add_left_eq_self]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)

theorem transl_map {ι : Type} [Fintype ι] (μ : Measure x.K) [μ.IsAddHaarMeasure] (b : ι → x.K) :
    (Measure.pi fun _ : ι => μ).map (fun y => y + b) = Measure.pi fun _ : ι => μ := by
  have h1 : (fun y : ι → x.K => y + b) = (fun y => b + y) := by funext y; rw [add_comm]
  rw [h1, map_add_left_eq_self]

theorem shear_pi {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure x.K) [μ.IsAddHaarMeasure]
    (P : ι → Prop) [DecidablePred P] (h : (ι → x.K) → ι → x.K) (hm : Measurable h)
    (hz : ∀ y i, ¬ P i → h y i = 0) (hdep : ∀ y y' : ι → x.K, (∀ i, ¬ P i → y i = y' i) → h y = h y') :
    (Measure.pi fun _ : ι => μ).map (fun y => y + h y) = Measure.pi fun _ : ι => μ := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => x.K) P
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) P
  let hh : ({i // ¬ P i} → x.K) → {i // P i} → x.K := fun b i => h (e.symm (0, b)) i
  have hhm : Measurable hh := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
    exact (measurable_pi_apply (i : ι)).comp (hm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
  have hs := map_prod_skew_left_eq_smul (Measure.pi fun _ : {i // P i} => μ) (Measure.pi fun _ : {i // ¬ P i} => μ)
    (fun b a => hh b + a) ((hhm.comp measurable_fst).add measurable_snd) 1
    (fun b => by rw [one_smul]; exact map_add_left_eq_self _ _)
  rw [one_smul] at hs
  have hG : Measurable (fun p : ({i // P i} → x.K) × ({i // ¬ P i} → x.K) => (hh p.2 + p.1, p.2)) :=
    ((hhm.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  have eq : (fun y : ι → x.K => y + h y) =
      e.symm ∘ ((fun p : ({i // P i} → x.K) × ({i // ¬ P i} → x.K) => (hh p.2 + p.1, p.2)) ∘ e) := by
    funext y
    funext i
    have hd : h y = h (e.symm (0, fun i : {i // ¬ P i} => y i)) := hdep _ _ fun i hi => by
      show y i = (Equiv.piEquivPiSubtypeProd P (fun _ : ι => x.K)).symm (0, fun i : {i // ¬ P i} => y i) i
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    show y i + h y i = (Equiv.piEquivPiSubtypeProd P (fun _ : ι => x.K)).symm
      (hh (fun j : {i // ¬ P i} => y j) + (fun j : {i // P i} => y j), fun j : {i // ¬ P i} => y j) i
    by_cases hi : P i
    · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, Pi.add_apply, hh]
      rw [hd, add_comm]
    · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg hi, hz y i hi, add_zero]
  rw [eq, ← Measure.map_map e.symm.measurable (hG.comp e.measurable), ← Measure.map_map hG e.measurable, he.map_eq, hs,
    he.symm.map_eq]

end K
end ArtinGaloisProofs.StepLeftSideReduction
