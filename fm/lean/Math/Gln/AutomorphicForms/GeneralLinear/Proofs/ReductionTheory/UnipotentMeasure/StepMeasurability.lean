import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ColumnCoordinates

open RamanujanSelberg MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis

section adele
variable {k : Type} [Field k] [NumberField k] {n l : ℕ}

theorem box_mono {C C' : ℝ} (h : C ≤ C') {x : Ad k} (hx : x ∈ box C) : x ∈ box C' := ⟨hx.1.trans h, hx.2⟩
theorem box0 : (0 : Ad k) ∈ box ‖(1 : EE k)‖ := ⟨by rw [map_zero, norm_zero]; exact norm_nonneg _, fun v => by
  rw [map_zero, norm_zero]; exact zero_le_one⟩
theorem one_mem_box_norm_one : (1 : Ad k) ∈ box ‖(1 : EE k)‖ := ⟨by rw [map_one], fun v => by rw [map_one, norm_one]⟩
theorem box_neg {C : ℝ} {x : Ad k} (hx : x ∈ box C) : -x ∈ box C :=
  ⟨by rw [map_neg, norm_neg]; exact hx.1, fun v => by rw [map_neg, norm_neg]; exact hx.2 v⟩

theorem col_mem_boundedSet (M : MatApi (Ad k) n) {R : ℝ} {x : Fin l → Ad k} (hR : ∀ a, x a ∈ box R) :
    (col l x : G k n) ∈ BoundedEntriesSet₂ (max R ‖(1 : EE k)‖) := by
  set C := max R ‖(1 : EE k)‖
  have entry : ∀ z : Fin l → Ad k, (∀ a, z a ∈ box C) → ∀ a b, (col l z : G k n).val a b ∈ box C := by
    intro z hz a b
    rw [GeneralLinearForms.Proofs₂.MatrixChangeOfRing.col_ap]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, dif_neg (fun h => by obtain ⟨h1, h2⟩ := h; omega), add_zero]
      exact box_mono (le_max_right _ _) one_mem_box_norm_one
    · rw [if_neg hab, zero_add]
      split_ifs
      · exact hz _
      · exact box_mono (le_max_right _ _) box0
  have hx : ∀ a, x a ∈ box C := fun a => box_mono (le_max_left _ _) (hR a)
  intro a b
  refine ⟨entry x hx a b, ?_⟩
  rw [Units.inv_eq_val_inv, inv_eq_of_mul_eq_one_right (col_mul_neg M x)]
  exact entry (-x) (fun a => box_neg (hx a)) a b

variable [AdeleTopologyProperties k]

theorem measurableSet_columnUnipotent (hc : St_cont) (l : ℕ) : MeasurableSet {y : G k n | IsUnipotentTrivialColumns₂ l y} := by
  have he : ∀ a b, Measurable fun g : G k n => g.val a b := fun a b => ((hc k n 0).2.2.2 a b).measurable
  have e : {y : G k n | IsUnipotentTrivialColumns₂ l y} =
      ⋂ a, ⋂ b, {y : G k n | (b ≤ a ∨ b.val < l) → y.val a b = if a = b then 1 else 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h a b hab
      rcases hab with hb | hb
      · exact h.1 a b hb
      · by_cases e : a = b
        · subst e; exact h.1 a a le_rfl
        · rw [if_neg e]; exact h.2 a b hb e
    · intro h
      exact ⟨fun a b hb => h a b (Or.inl hb), fun a b hb hab => by rw [h a b (Or.inr hb), if_neg hab]⟩
  rw [e]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hP : (b ≤ a ∨ b.val < l)
  · simp only [hP, true_implies]
    exact he a b (measurableSet_singleton _)
  · simp only [hP, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

theorem meas_phi (hc : St_cont) :
    Measurable fun p : (Fin l → Ad k) × G k n => p.2 * col l p.1 :=
  (continuous_snd.mul ((hc k n l).1.comp continuous_fst)).measurable

theorem lint (hc : St_cont) {ν : Measure (G k n)} [SFinite ν] (f : G k n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂columnStepMeasure l ν = ∫⁻ x, ∫⁻ y, f (y * col l x) ∂ν ∂muP k (Fin l) := by
  unfold columnStepMeasure
  rw [lintegral_map hf (meas_phi hc)]
  exact lintegral_prod (fun p : (Fin l → Ad k) × G k n => f (p.2 * col l p.1)) (hf.comp (meas_phi hc)).aemeasurable

theorem meas_B (hM : St_mat) (hsa : St_sa) (hc : St_cont) (hl : l < n) {B : Set (G k n)}
    (hB : ∀ y ∈ B, IsUnipotentTrivialColumns₂ (l + 1) y) (hmB : MeasurableSet B) : MeasurableSet (columnStepDomain l B) := by
  unfold columnStepDomain
  rw [setOf_mul_col_eq (hM (Ad k) n) hl _ B hB]
  have hcv : Continuous (cv hl : G k n → Fin l → Ad k) := continuous_pi fun a => (hc k n l).2.2.2 _ _
  exact (hcv.measurable (MeasurableSet.univ_pi fun _ => (hsa k).2.1)).inter
    ((continuous_id.mul ((hc k n l).1.comp hcv.neg)).measurable hmB)

end adele

end GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage
