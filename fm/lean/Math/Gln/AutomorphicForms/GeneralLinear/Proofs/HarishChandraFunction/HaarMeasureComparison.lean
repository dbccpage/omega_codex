import Gln.AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.IntegrationOnMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}

structure LF (μ : Measure K) (d : ℕ) (Kp : ∀ n, Subgroup (GL (Fin n) K)) : Prop where
  haar : μ.IsAddHaarMeasure
  pos : 0 < d
  null : μ {0} = 0
  scal : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (‖a‖ ^ d)⁻¹ • μ
  nt : ∃ a : K, 1 < ‖a‖
  lin : ∀ n, (∀ᵐ x ∂muM μ n n, IsUnit (of x)) ∧
    (∀ g : GL (Fin n) K, (muM μ n n).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal ((‖g.val.det‖ ^ d)⁻¹ ^ n) • muM μ n n) ∧
    ∀ g : GL (Fin n) K, (muM μ n n).map (fun x => of.symm (of x * g.val)) = ENNReal.ofReal ((‖g.val.det‖ ^ d)⁻¹ ^ n) • muM μ n n
  cpt : ∀ n, IsCompact (Kp n : Set (GL (Fin n) K)) ∧ ∀ κ ∈ Kp n, HasEntriesBoundedBy 1 κ ∧ ‖κ.val.det‖ = 1
  iw : ∀ n (g : GL (Fin n) K) C, HasEntriesBoundedBy C g → ∃ y t κ, Uni y ∧ κ ∈ Kp n ∧ g = y * dg t * κ ∧ ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C
  car : ∀ n (g : GL (Fin n) K), ∃ x ∈ Kp n, ∃ x' ∈ Kp n, ∃ t, g = x * dg t * x'
  perm : ∀ n (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) K), g.val = σ.permMatrix K → g ∈ Kp n
  up : ∀ n, ∀ κ ∈ Kp n, up n.le_succ κ ∈ Kp (n + 1)

def w (d : ℕ) (x : Mx n K) : ℝ := (‖(of x).det‖ ^ d)⁻¹ ^ n
def f (d : ℕ) (x : Mx n K) : ℝ≥0∞ := ENNReal.ofReal (w d x)
def rho (d : ℕ) (μ : Measure K) : Measure (Mx n K) := (muM μ n n).withDensity (f d)
def nu (d : ℕ) (μ : Measure K) : Measure (GL (Fin n) K) := (rho d μ).comap e

lemma wm : Measurable (w d : Mx n K → ℝ) := ((cont_det.norm.pow d).measurable.inv).pow_const n
lemma fm : Measurable (f d : Mx n K → ℝ≥0∞) := ENNReal.measurable_ofReal.comp wm
lemma w_mul (x y : Mx n K) : w d (of.symm (of x * of y)) = w d x * w d y := by
  have h2 : (of (of.symm (of x * of y))).det = (of x).det * (of y).det := Matrix.det_mul _ _
  rw [w, w, w, h2, norm_mul, mul_pow, mul_inv, mul_pow]
lemma w_pos (g : GL (Fin n) K) : 0 < w d (e g) := by
  have h2 : (of (e g)).det = g.val.det := rfl
  have := norm_pos_iff.2 (det_ne g)
  rw [w, h2]; positivity
lemma w_cont : Continuous fun g : GL (Fin n) K => w d (e g) :=
  ((((cont_det.comp emb.continuous).norm).pow d).inv₀ fun g => pow_ne_zero _ (norm_ne_zero_iff.2 (det_ne g))).pow n

theorem rho_map (μ : Measure K) (T : Mx n K → Mx n K) (hT : Measurable T) (c : ℝ) (hc : 0 < c)
    (hw : ∀ x, w d (T x) = c * w d x) (hs : (muM μ n n).map T = ENNReal.ofReal c • muM μ n n) :
    (rho d μ).map T = rho d μ := by
  ext S hS
  have hf : Measurable (f d : Mx n K → ℝ≥0∞) := fm
  rw [Measure.map_apply hT hS, rho, withDensity_apply _ (hT hS), withDensity_apply _ hS]
  have h1 := setLIntegral_map (μ := muM μ n n) hS hf hT
  rw [hs, Measure.restrict_smul, lintegral_smul_measure] at h1
  have h2 : ∀ x : Mx n K, f d (T x) = ENNReal.ofReal c * f d x := by
    intro x
    simp only [f, hw]
    rw [ENNReal.ofReal_mul hc.le]
  simp only [h2] at h1
  rw [lintegral_const_mul _ hf, smul_eq_mul] at h1
  exact ((ENNReal.mul_right_inj (by simpa using hc) ENNReal.ofReal_ne_top).1 h1).symm

theorem map_nu (μ : Measure K) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) : (nu d μ).map e = rho (n := n) d μ := by
  rw [nu, me.map_comap, range_e]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (withDensity_absolutelyContinuous _ _).ae_le hU

theorem nu_map (μ : Measure K) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (τ : GL (Fin n) K → GL (Fin n) K)
    (hτ : Measurable τ) (T : Mx n K → Mx n K) (hT : Measurable T) (hc : ∀ g, e (τ g) = T (e g))
    (h : (rho d μ).map T = rho d μ) : (nu d μ).map τ = nu d μ := by
  have h1 : ((nu d μ).map τ).map e = (nu d μ).map e := by
    rw [Measure.map_map me.measurable hτ]
    have : e ∘ τ = T ∘ (e : GL (Fin n) K → Mx n K) := funext hc
    rw [this, ← Measure.map_map hT me.measurable, map_nu μ hU, h]
  rw [← me.comap_map ((nu d μ).map τ), h1, me.comap_map]

theorem nu_apply (μ : Measure K) (S : Set (GL (Fin n) K)) (hS : MeasurableSet S) : nu d μ S = ∫⁻ x in e '' S, f d x ∂muM μ n n := by
  rw [nu, me.comap_apply, rho, withDensity_apply _ (me.measurableSet_image.2 hS)]

variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem muH (L : LF μ d Kp) (n : ℕ) : (muM μ n n).IsAddHaarMeasure := by
  have := L.haar
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  unfold muM; infer_instance

theorem nuR (L : LF μ d Kp) (n : ℕ) : (nu (n := n) d μ).IsMulRightInvariant := ⟨fun g =>
  nu_map μ (L.lin n).1 _ (measurable_mul_const g) (fun x => of.symm (of x * g.val)) (measurable_matrix_mul_right _) (fun _ => rfl)
    (rho_map μ _ (measurable_matrix_mul_right _) _ (w_pos g) (fun x => (w_mul x (e g)).trans (mul_comm _ _)) ((L.lin n).2.2 g))⟩

theorem nuH (L : LF μ d Kp) (n : ℕ) : (nu (n := n) d μ).IsHaarMeasure := by
  have := muH L n
  have hf : Measurable (f d : Mx n K → ℝ≥0∞) := fm
  exact
  { lt_top_of_isCompact := by
      intro C hC
      have hC' : IsCompact (e '' C : Set (Mx n K)) := hC.image emb.continuous
      obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (w_cont (d := d)).continuousOn
      rw [nu_apply μ C hC.measurableSet]
      calc ∫⁻ x in e '' C, f d x ∂muM μ n n ≤ ∫⁻ _ in e '' C, ENNReal.ofReal B ∂muM μ n n := by
            refine setLIntegral_mono' hC'.measurableSet ?_
            rintro _ ⟨g, hg, rfl⟩
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB g hg))
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC'.measure_lt_top
    map_mul_left_eq_self := fun g => nu_map μ (L.lin n).1 _ (measurable_const_mul g) (fun x => of.symm (g.val * of x)) (measurable_matrix_mul_left _) (fun _ => rfl)
      (rho_map μ _ (measurable_matrix_mul_left _) _ (w_pos g) (fun x => w_mul (e g) x) ((L.lin n).2.1 g))
    open_pos := by
      intro U hU' hne
      have hV : IsOpen (e '' U : Set (Mx n K)) := emb.isOpenMap _ hU'
      rw [nu_apply μ U hU'.measurableSet]
      apply ne_of_gt
      rw [setLIntegral_pos_iff hf]
      refine lt_of_lt_of_le (hV.measure_pos (muM μ n n) (hne.image _)) (measure_mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, u, hu, rfl⟩
      simp only [Function.mem_support, f, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact w_pos u }

theorem nu_le (L : LF μ d Kp) (C : Set (GL (Fin n) K)) (hC : IsCompact C) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ F : Mx n K → ℝ≥0∞, Measurable F →
    ∫⁻ g in C, F (e g) ∂nu d μ ≤ c * ∫⁻ x in e '' C, F x ∂muM μ n n := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (w_cont (d := d)).continuousOn
  have hC' : MeasurableSet (e '' C : Set (Mx n K)) := (hC.image emb.continuous).measurableSet
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun F hF => ?_⟩
  have h1 : ∫⁻ g in C, F (e g) ∂nu d μ = ∫⁻ x in e '' C, F x ∂rho d μ := by
    rw [← map_nu μ (L.lin n).1, setLIntegral_map hC' hF me.measurable, emb.injective.preimage_image]
  rw [h1, rho, setLIntegral_withDensity_eq_setLIntegral_mul _ fm hF hC', ← lintegral_const_mul _ hF]
  refine setLIntegral_mono' hC' ?_
  rintro _ ⟨g, hg, rfl⟩
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB g hg))) _

theorem le_nu (C : Set (GL (Fin n) K)) (hC : IsCompact C) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ S ⊆ C, MeasurableSet S →
    c * muM μ n n (e '' S) ≤ nu d μ S := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn ((w_cont (d := d)).inv₀ fun g => (w_pos g).ne').continuousOn
  refine ⟨ENNReal.ofReal (|B| + 1)⁻¹, by simp; positivity, fun S hS hm => ?_⟩
  rw [nu_apply μ S hm, ← setLIntegral_const]
  refine setLIntegral_mono' (me.measurableSet_image.2 hm) ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (w_pos g) ?_)
  have := (le_abs_self _).trans (hB g (hS hg))
  have := le_abs_self B
  simp only [Pi.inv_apply] at *
  linarith

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
