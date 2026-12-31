import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.DeterminantScaling

noncomputable section
namespace GeneralLinearForms.Arcs.LocalHaarMeasure
open MeasureTheory Matrix Topology GeneralLinearForms.GodementJacquet.LocalFieldLinearChange
open scoped Classical ENNReal NNReal

theorem key {Γ X : Type} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] [MeasurableInv Γ] [MeasurableSpace X]
    (l : Measure Γ) [SFinite l] [l.IsMulRightInvariant] (ν : Measure X) [SFinite ν] (J : X → Γ) (hJ : Measurable J)
    (A : Set Γ) (hA : MeasurableSet A) (V : ℝ≥0∞) (hV : ∀ y, ν {x | y * (J x)⁻¹ ∈ A} = V) :
    ((l.restrict A).prod ν).map (fun p => p.1 * J p.2) = V • l := by
  have hm : Measurable (fun p : Γ × X => p.1 * J p.2) := measurable_fst.mul (hJ.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul, Measure.prod_apply_symm (hm hs)]
  have hT : MeasurableSet {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A} :=
    (measurable_fst hs).inter ((measurable_fst.mul (hJ.comp measurable_snd).inv) hA)
  have h1 : ∀ x, (l.restrict A) ((fun y => (y, x)) ⁻¹' ((fun p : Γ × X => p.1 * J p.2) ⁻¹' s)) =
      l ((fun y => (y, x)) ⁻¹' {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A}) := by
    intro x
    rw [Measure.restrict_apply ((hm hs).preimage (by fun_prop)),
      ← measure_preimage_mul_right l (J x) ((fun y => (y, x)) ⁻¹' {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A})]
    congr 1
    ext y
    simp
  simp_rw [h1]
  rw [← Measure.prod_apply_symm hT, Measure.prod_apply hT]
  have h2 : ∀ y, ν (Prod.mk y ⁻¹' {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A}) = s.indicator (fun _ => V) y := by
    intro y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, ← hV y]
      congr 1
      ext x
      simp [hy]
    · rw [Set.indicator_of_notMem hy]
      convert measure_empty (μ := ν)
      ext x
      simp [hy]
  simp_rw [h2]
  rw [lintegral_indicator hs, setLIntegral_const]

theorem rows_map' {ι α : Type} [Fintype ι] [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (f : α → α)
    (hf : Measurable f) (r : ℝ) (hr : 0 ≤ r) (h : ν.map f = ENNReal.ofReal r • ν) :
    (Measure.pi fun _ : ι => ν).map (fun x i => f (x i)) = ENNReal.ofReal (r ^ Fintype.card ι) • Measure.pi fun _ : ι => ν := by
  have h' : ν.map f = r.toNNReal • ν := by rw [h]; rfl
  rw [rows_map ν f hf _ h', ENNReal.ofReal_pow hr]
  rfl

variable {K : Type} [NormedField K] {n : ℕ}

theorem continuous_det_of : Continuous fun x : Fin n → Fin n → K => (of x).det :=
  (continuous_id : Continuous fun y : Matrix (Fin n) (Fin n) K => y).matrix_det

theorem det_ne (g : GL (Fin n) K) : g.val.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero

theorem range_val : Set.range (fun x : GL (Fin n) K => of.symm x.1) = {x | (of x).det ≠ 0} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact det_ne g
  · intro h
    exact ⟨((isUnit_iff_isUnit_det _).2 (Ne.isUnit h)).unit, rfl⟩

theorem openEmb : IsOpenEmbedding (fun x : GL (Fin n) K => of.symm x.1) := by
  refine ⟨?_, ?_⟩
  · exact Units.isEmbedding_val_mk' (M := Matrix (Fin n) (Fin n) K) (f := fun x => x⁻¹)
      (fun x hx => (continuousAt_matrix_inv x (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 hx).ne_zero)).continuousWithinAt)
      (fun u => (Matrix.coe_units_inv u).symm)
  · rw [range_val]
    exact isOpen_ne_fun continuous_det_of continuous_const

theorem exists_shift [IsUltrametricDist K] (x : Matrix (Fin n) (Fin n) K) :
    ∃ ε : Fin n → Bool, 1 ≤ ‖(x + diagonal fun i => if ε i then 1 else 0).det‖ := by
  have h : ∀ S : Finset (Fin n), ∃ ε : Fin n → Bool,
      1 ≤ ‖(of fun i => if i ∈ S then (x + diagonal fun i => if ε i then (1 : K) else 0) i else (1 : Matrix _ _ K) i).det‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => true, by
        have : (of fun i => (1 : Matrix (Fin n) (Fin n) K) i) = 1 := rfl
        simp [this]⟩
    | insert a S ha ih =>
      obtain ⟨ε, hε⟩ := ih
      set M := (of fun i => if i ∈ S then (x + diagonal fun i => if ε i then (1 : K) else 0) i else (1 : Matrix _ _ K) i) with hM
      have e : ∀ b : Bool, (of fun i => if i ∈ insert a S then (x + diagonal fun i => if Function.update ε a b i then (1 : K) else 0) i
          else (1 : Matrix _ _ K) i) = M.updateRow a (x a + if b then (1 : Matrix _ _ K) a else 0) := by
        intro b
        ext i j
        by_cases hi : i = a
        · subst hi
          cases b <;> simp [diagonal_apply, one_apply]
        · by_cases hS : i ∈ S <;> simp [hM, hi, hS, diagonal_apply, updateRow_ne]
      have e0 : M.updateRow a ((1 : Matrix _ _ K) a) = M := by
        have : (1 : Matrix (Fin n) (Fin n) K) a = M a := by ext j; simp [hM, ha]
        rw [this, updateRow_eq_self]
      by_contra hc
      push Not at hc
      have h1 := hc (Function.update ε a true)
      have h2 := hc (Function.update ε a false)
      rw [e] at h1 h2
      simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at h1 h2
      rw [det_updateRow_add, e0] at h1
      have h3 := IsUltrametricDist.norm_add_le_max ((M.updateRow a (x a)).det + M.det) (-(M.updateRow a (x a)).det)
      rw [norm_neg, add_neg_cancel_comm] at h3
      exact absurd (hε.trans h3) (not_le.2 (max_lt h1 h2))
  obtain ⟨ε, hε⟩ := h Finset.univ
  simp only [Finset.mem_univ, ite_true] at hε
  exact ⟨ε, hε⟩

theorem norm_det_le [IsUltrametricDist K] (x : Matrix (Fin n) (Fin n) K) (h : ∀ i j, ‖x i j‖ ≤ 1) : ‖x.det‖ ≤ 1 := by
  rw [det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖∏ i, x (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using this

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] (μ : Measure K) [SigmaFinite μ] [μ.IsAddRightInvariant]
  (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ)
include hs

theorem left_map (g : GL (Fin n) K) : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).map (fun x => of.symm (g.val * of x)) =
    ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ := by
  have e : (fun x : Fin n → Fin n → K => of.symm (g.val * of x)) =
      (fun (z : Fin n → Fin n → K) a b => z b a) ∘ ((fun y b => g.val *ᵥ y b) ∘ (fun (x : Fin n → Fin n → K) b a => x a b)) := by
    funext x a b
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have hR : Measurable (fun (y : Fin n → Fin n → K) b => g.val *ᵥ y b) :=
    Measurable.of_eval fun b => (cont_mulVec _).measurable.comp (measurable_pi_apply b)
  rw [e, ← Measure.map_map (tr_mp μ).measurable (hR.comp (tr_mp μ).measurable),
    ← Measure.map_map hR (tr_mp μ).measurable]
  rw [(tr_mp μ).map_eq, rows_map' _ _ (cont_mulVec _).measurable _ (inv_nonneg.2 (norm_nonneg _)) (vec_map μ hs _ (det_ne g)),
    Measure.map_smul _ (tr_mp μ).measurable.aemeasurable, (tr_mp μ).map_eq, Fintype.card_fin]

theorem right_map (g : GL (Fin n) K) : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).map (fun x => of.symm (of x * g.val)) =
    ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ := by
  have hg : g.val.transpose.det ≠ 0 := by rw [det_transpose]; exact det_ne g
  have e : (fun x : Fin n → Fin n → K => of.symm (of x * g.val)) = (fun x a => g.val.transpose *ᵥ x a) := by
    funext x a b
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [e, rows_map' _ _ (cont_mulVec _).measurable _ (inv_nonneg.2 (norm_nonneg _)) (vec_map μ hs _ hg), det_transpose,
    Fintype.card_fin]

omit hs in
theorem dens_meas : Measurable fun x : Fin n → Fin n → K => (‖(of x).det‖ₑ ^ n)⁻¹ :=
  (continuous_det_of.measurable.enorm.pow_const n).inv

omit hs in
theorem dens_inv (m : Measure (Fin n → Fin n → K)) (T : (Fin n → Fin n → K) → Fin n → Fin n → K) (hT : Measurable T) (d : K) (hd : d ≠ 0)
    (h1 : ∀ x, (of (T x)).det = d * (of x).det) (h2 : m.map T = ENNReal.ofReal (‖d‖⁻¹ ^ n) • m) (s : Set _) (hs : MeasurableSet s) :
    (m.withDensity fun x => (‖(of x).det‖ₑ ^ n)⁻¹) (T ⁻¹' s) = (m.withDensity fun x => (‖(of x).det‖ₑ ^ n)⁻¹) s := by
  have a0 : ‖d‖ₑ ^ n ≠ 0 := pow_ne_zero _ (by simpa using hd)
  have a1 : ‖d‖ₑ ^ n ≠ ∞ := ENNReal.pow_ne_top enorm_ne_top
  have a2 : ENNReal.ofReal (‖d‖⁻¹ ^ n) = (‖d‖ₑ ^ n)⁻¹ := by
    rw [inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.2 hd) _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h3 := setLIntegral_map (μ := m) hs (dens_meas (n := n)) hT
  rw [h2, Measure.restrict_smul, lintegral_smul_measure, a2, smul_eq_mul] at h3
  simp_rw [h1, enorm_mul, mul_pow, ENNReal.mul_inv (Or.inl a0) (Or.inl a1)] at h3
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 a0)] at h3
  rw [withDensity_apply _ (hT hs), withDensity_apply _ hs]
  exact ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 a1) (ENNReal.inv_ne_top.2 a0)).1 h3).symm

end GeneralLinearForms.Arcs.LocalHaarMeasure
