import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.A6Nest

theorem integrable_fst_mul_of_ae_bounded {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {ρ : Measure Z}
    [SigmaFinite ν] [IsFiniteMeasure ρ] {g : Y → ℂ} (hg : Integrable g ν) {b : Y × Z → ℂ}
    (hb : AEStronglyMeasurable b (ν.prod ρ)) {C : ℝ} (hC : ∀ᵐ p ∂(ν.prod ρ), ‖b p‖ ≤ C) :
    Integrable (fun p => g p.1 * b p) (ν.prod ρ) := by
  have := (hg.comp_fst ρ).bdd_mul hb hC
  simpa [mul_comm] using this

set_option backward.isDefEq.respectTransparency false in
theorem int_pi_cons {n : ℕ} {E : Fin (n + 1) → Type*} {mE : ∀ i, MeasurableSpace (E i)}
    (μ : (i : Fin (n + 1)) → Measure (E i)) [∀ i, SigmaFinite (μ i)] (f : ((i : Fin (n + 1)) → E i) → ℂ) :
    ∫ x, f x ∂(Measure.pi μ) =
      ∫ p : E 0 × ((i : Fin n) → E i.succ), f (Fin.cons p.1 p.2) ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
    Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

set_option backward.isDefEq.respectTransparency false in
theorem integrable_pi_cons {n : ℕ} {E : Fin (n + 1) → Type*} {mE : ∀ i, MeasurableSpace (E i)}
    (μ : (i : Fin (n + 1)) → Measure (E i)) [∀ i, SigmaFinite (μ i)] (f : ((i : Fin (n + 1)) → E i) → ℂ) :
    Integrable f (Measure.pi μ) ↔
      Integrable (fun p : E 0 × ((i : Fin n) → E i.succ) => f (Fin.cons p.1 p.2)) ((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
    Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

theorem merge {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [IsFiniteMeasure μ] [SigmaFinite ν] [IsFiniteMeasure ρ]
    {g : Y → ℂ} (hg : Integrable g ν) {H : X → Y → Z → ℂ}
    (hH : AEStronglyMeasurable (fun p : Y × X × Z => H p.2.1 p.1 p.2.2) (ν.prod (μ.prod ρ)))
    (hH' : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun p : Y × Z => H x p.1 p.2) (ν.prod ρ))
    {Sx : Set X} {Sz : Set Z} (hSx : ∀ᵐ x ∂μ, x ∈ Sx) (hSz : ∀ᵐ z ∂ρ, z ∈ Sz) {C : ℝ}
    (hC : ∀ x ∈ Sx, ∀ y, ∀ z ∈ Sz, ‖H x y z‖ ≤ C) :
    ∫ x, (∫ y, g y * ∫ z, H x y z ∂ρ ∂ν) ∂μ = ∫ y, g y * ∫ p, H p.1 y p.2 ∂(μ.prod ρ) ∂ν := by
  have hI : Integrable (fun p : Y × X × Z => g p.1 * H p.2.1 p.1 p.2.2) (ν.prod (μ.prod ρ)) := by
    refine integrable_fst_mul_of_ae_bounded hg hH (C := C) ?_
    have h1 : ∀ᵐ p ∂(ν.prod (μ.prod ρ)), p.2.1 ∈ Sx :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae hSx
    have h2 : ∀ᵐ p ∂(ν.prod (μ.prod ρ)), p.2.2 ∈ Sz :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hSz
    filter_upwards [h1, h2] with p hp1 hp2 using hC _ hp1 _ _ hp2
  have e1 : ∫ y, g y * ∫ p, H p.1 y p.2 ∂(μ.prod ρ) ∂ν = ∫ p, ∫ y, g y * H p.1 y p.2 ∂ν ∂(μ.prod ρ) := by
    simp_rw [← integral_const_mul]
    exact integral_integral_swap (f := fun y (p : X × Z) => g y * H p.1 y p.2) hI
  rw [e1, integral_prod _ hI.integral_prod_right]
  refine integral_congr_ae ?_
  filter_upwards [hSx, hH'] with x hx hmx
  simp_rw [← integral_const_mul]
  symm
  refine integral_integral_swap (f := fun (z : Z) (y : Y) => g y * H x y z) ?_
  have hI2 : Integrable (fun p : Y × Z => g p.1 * H x p.1 p.2) (ν.prod ρ) := by
    refine integrable_fst_mul_of_ae_bounded hg hmx (C := C) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ρ)).ae hSz] with p hp using hC _ hx _ _ hp
  exact hI2.swap


theorem int_inner {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {ρ : Measure Z}
    [SFinite ν] [IsFiniteMeasure ρ] {g : Y → ℂ} (hg : Integrable g ν) {H : Y → Z → ℂ}
    (hH : Measurable fun p : Y × Z => H p.1 p.2) {Sz : Set Z} (hSz : ∀ᵐ z ∂ρ, z ∈ Sz) {C : ℝ}
    (hC : ∀ y, ∀ z ∈ Sz, ‖H y z‖ ≤ C) :
    Integrable (fun y => g y * ∫ z, H y z ∂ρ) ν := by
  refine hg.mul_bdd (StronglyMeasurable.integral_prod_right (f := H) hH.stronglyMeasurable).aestronglyMeasurable
    (c := C * ρ.real Set.univ) (Filter.Eventually.of_forall fun y => ?_)
  exact norm_integral_le_of_norm_le_const (by filter_upwards [hSz] with z hz using hC y z hz)

theorem norm_integral_mul_integral_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {ρ : Measure Z}
    [IsFiniteMeasure ρ] {g : Y → ℂ} (hg : Integrable g ν) {H : Y → Z → ℂ}
    {Sz : Set Z} (hSz : ∀ᵐ z ∂ρ, z ∈ Sz) {C : ℝ} (hC : ∀ y, ∀ z ∈ Sz, ‖H y z‖ ≤ C) :
    ‖∫ y, g y * ∫ z, H y z ∂ρ ∂ν‖ ≤ (∫ y, ‖g y‖ ∂ν) * (C * ρ.real Set.univ) := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (by filter_upwards [hSz] with z hz using hC y z hz))
    (norm_nonneg _)

theorem int_outer {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite μ] [SFinite ν] [IsFiniteMeasure ρ]
    {a : X → ℂ} (ha : Integrable a μ) {g : Y → ℂ} (hg : Integrable g ν) {H : X → Y → Z → ℂ}
    (hH : Measurable fun p : X × Y × Z => H p.1 p.2.1 p.2.2) {Sx : Set X} {Sz : Set Z}
    (hSx : ∀ᵐ x ∂μ, x ∈ Sx) (hSz : ∀ᵐ z ∂ρ, z ∈ Sz) {C : ℝ}
    (hC : ∀ x ∈ Sx, ∀ y, ∀ z ∈ Sz, ‖H x y z‖ ≤ C) :
    Integrable (fun x => a x * ∫ y, g y * ∫ z, H x y z ∂ρ ∂ν) μ := by
  have hm : StronglyMeasurable fun q : X × Y => ∫ z, H q.1 q.2 z ∂ρ := by
    have : Measurable fun p : (X × Y) × Z => H p.1.1 p.1.2 p.2 :=
      hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact StronglyMeasurable.integral_prod_right (f := fun (q : X × Y) (z : Z) => H q.1 q.2 z) this.stronglyMeasurable
  have hG : AEStronglyMeasurable (fun x => ∫ y, g y * ∫ z, H x y z ∂ρ ∂ν) μ := by
    have : AEStronglyMeasurable (fun q : X × Y => g q.2 * ∫ z, H q.1 q.2 z ∂ρ) (μ.prod ν) :=
      hg.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable
    exact this.integral_prod_right'
  refine ha.mul_bdd hG (c := (∫ y, ‖g y‖ ∂ν) * (C * ρ.real Set.univ)) ?_
  filter_upwards [hSx] with x hx
  exact norm_integral_mul_integral_le hg hSz (fun y z hz => hC x hx y z hz)

theorem int_two {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite μ] [SFinite ν] [IsFiniteMeasure ρ]
    {a : X → ℂ} (ha : Integrable a μ) {g : Y → ℂ} (hg : Integrable g ν) {H : X → Y → Z → ℂ}
    (hH : Measurable fun p : X × Y × Z => H p.1 p.2.1 p.2.2) {Sz : Set Z} (hSz : ∀ᵐ z ∂ρ, z ∈ Sz) {C : ℝ}
    (hC : ∀ x y, ∀ z ∈ Sz, ‖H x y z‖ ≤ C) :
    Integrable (fun q : X × Y => a q.1 * (g q.2 * ∫ z, H q.1 q.2 z ∂ρ)) (μ.prod ν) := by
  have hm : StronglyMeasurable fun q : X × Y => ∫ z, H q.1 q.2 z ∂ρ := by
    have : Measurable fun p : (X × Y) × Z => H p.1.1 p.1.2 p.2 :=
      hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact StronglyMeasurable.integral_prod_right (f := fun (q : X × Y) (z : Z) => H q.1 q.2 z) this.stronglyMeasurable
  have := (ha.mul_prod hg).mul_bdd hm.aestronglyMeasurable (c := C * ρ.real Set.univ)
    (Filter.Eventually.of_forall fun q =>
      norm_integral_le_of_norm_le_const (by filter_upwards [hSz] with z hz using hC q.1 q.2 z hz))
  simpa [mul_assoc] using this

end ArtinGaloisProofs.A6Nest
