import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.ProjectionToSpecialLinear
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.HaarInversion
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF nuH nuR)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
local notation "Γ" => SL (n + 1) K
namespace sl
def E (t : K) : 𝔾 := gl n (diagonal (Fin.cons t 1))
theorem E_meas : Measurable (E : K → 𝔾) := meas_a.comp (measurable_pi_iff.2 fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop)
theorem E_eq {t : K} (h : t ≠ 0) : (E t : 𝔾) = D (Units.mk0 t h) := gl_eq (D_val _)
theorem a1_det {x : Fin n → K} (h : ∀ i, x i ≠ 0) : (diagonal (Fin.cons (∏ i, x i)⁻¹ x : Fin (n + 1) → K)).det = 1 := by
  rw [det_diagonal, Fin.prod_univ_succ]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => h i)
theorem ae_det_a (L : LF τ d Kp) : ∀ᵐ y ∂da1 τ d n, y.val.det = 1 :=
  (ae_map_iff meas_a1.aemeasurable (meas_det (measurableSet_singleton 1))).2 ((ae_pi L).mono fun x h => by
    show (gl n _).val.det = 1
    rw [gl_val (by rw [a1_det h]; exact one_ne_zero), a1_det h])
theorem mE (L : LF τ d Kp) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : Measurable fun a => ∫⁻ t, f (a * E t) ∂dm τ d := by
  have := sigmaFinite_mulHaar L
  exact Measurable.lintegral_prod_right (f := fun (a : 𝔾) (t : K) => f (a * E t)) (hf.comp (measurable_fst.mul (E_meas.comp measurable_snd)))
theorem split (L : LF τ d Kp) (h1 : St_line τ d) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂da τ d n = ∫⁻ a, ∫⁻ t, f (a * E t) ∂dm τ d ∂da1 τ d n := by
  have := sigmaFinite_mulHaar L
  have hm : Measurable fun z : K × (Fin n → K) => f (gl n (diagonal (Fin.cons z.1 z.2))) :=
    hf.comp (meas_a.comp (measurable_pi_iff.2 fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop))
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => dm τ d) 0).lintegral_comp hm
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, Fin.cons_self_tail] at e
  rw [lintegral_torusMeasure hf, lintegral_unimodularTorusMeasure (mE L hf), e, lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr_ae ((ae_pi L).mono fun x hx => ?_)
  have c0 : (∏ i, x i)⁻¹ ≠ 0 := inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hx i)
  have e2 := lintegral_map (μ := dm τ d) (hm.comp (measurable_prodMk_right (y := x))) (measurable_const_mul (∏ i, x i)⁻¹)
  rw [h1.1 _ c0] at e2
  refine e2.trans (lintegral_congr_ae ((ae_mulHaar_ne_zero L).mono fun t ht => ?_))
  refine congrArg f (gl_eq ?_)
  rw [E_eq ht, Units.val_mul, D_val, gl_val (by rw [a1_det hx]; exact one_ne_zero), diagonal_mul_diagonal]
  congr 1; funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem ex (L : LF τ d Kp) : ∃ m : Measure Γ, SFinite m ∧ ∀ f : 𝔾 → ℝ≥0∞, Measurable f →
    ∫⁻ s, f s.1 ∂m = ∫⁻ v, ∫⁻ y, ∫⁻ a, f (v * y * a) ∂da1 τ d n ∂dy τ n ∂dv τ n := by
  have := sFinite_dy (n := n) L
  have := sFinite_dv (n := n) L
  have := sFinite_unimodularTorusMeasure (n := n) L
  refine ⟨((dv τ n).mconv ((dy τ n).mconv (da1 τ d n))).map p, inferInstance, fun f hf => ?_⟩
  have hp : Measurable fun g : 𝔾 => f (p g).1 := hf.comp (meas_val.comp p_cont.measurable)
  rw [lintegral_map (f := fun s : Γ => f s.1) (hf.comp meas_val) p_cont.measurable, Measure.lintegral_mconv hp]
  refine lintegral_congr_ae (ae_det_v.mono fun v hv => ?_)
  refine (Measure.lintegral_mconv (f := fun g => f (p (v * g)).1) (hp.comp (measurable_const_mul v))).trans ?_
  refine lintegral_congr_ae (ae_det_y.mono fun y hy => lintegral_congr_ae ((ae_det_a L).mono fun a ha => ?_))
  have : v * y * a ∈ Γ := Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, Units.val_mul, Units.val_mul, det_mul, det_mul, hv, hy, ha]; simp)
  show f (p (v * (y * a))).1 = f _
  rw [← mul_assoc, p_val ⟨_, this⟩]

section
variable (L : LF τ d Kp) {m : Measure (SL (n + 1) K)} [SFinite m]
  (P : ∀ f : GL (Fin (n + 1)) K → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂nu d τ = ∫⁻ s, ∫⁻ t, f (s.1 * E t) ∂dm τ d ∂m)
include L P
theorem Q {φ : Γ → ℝ≥0∞} (hφ : Measurable φ) {β : K → ℝ≥0∞} (hβ : Measurable β) :
    ∫⁻ g : 𝔾, φ (p g) * β g.val.det ∂nu d τ = (∫⁻ s, φ s ∂m) * ∫⁻ t, β t ∂dm τ d := by
  rw [P (fun g => φ (p g) * β g.val.det) ((hφ.comp p_cont.measurable).mul (hβ.comp meas_det)), ← lintegral_mul_const _ hφ]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_const_mul _ hβ]
  refine lintegral_congr_ae ((ae_mulHaar_ne_zero L).mono fun t ht => ?_)
  simp only [E_eq ht, p_D, det_D, Units.val_mk0, Function.comp]
theorem conj {φ : Γ → ℝ≥0∞} (hφ : Measurable φ) (u : Kˣ) : ∫⁻ s, φ (p' (s.1 * D u)) ∂m = ∫⁻ s, φ s ∂m := by
  have := nuH L (n + 1)
  have := nuR L (n + 1)
  obtain ⟨β, hβ, b1⟩ := beta L
  have h2 : Measurable fun s : Γ => φ (p' (s.1 * D u)) := hφ.comp (p'_cont.measurable.comp (meas_val.mul_const _))
  have e1 := Q L P h2 hβ
  have e2 := Q L P hφ hβ
  rw [b1, mul_one] at e1 e2
  refine e1.symm.trans (Eq.trans ?_ (((lintegral_mul_left_eq_self (fun g : 𝔾 => φ (p (g * D u)) * β (g * D u).val.det) (D u)⁻¹).trans
    (lintegral_mul_right_eq_self (fun g : 𝔾 => φ (p g) * β g.val.det) (D u))).trans e2))
  refine lintegral_congr fun g => ?_
  have e : GeneralLinearGroup.det ((D u)⁻¹ * g * D u) = GeneralLinearGroup.det g := by simp
  have e' : ((D u)⁻¹ * g * D u).val.det = g.val.det := congrArg Units.val e
  rw [p_conj, e']
theorem Q' {φ : Γ → ℝ≥0∞} (hφ : Measurable φ) {β : K → ℝ≥0∞} (hβ : Measurable β) (b1 : ∫⁻ t, β t ∂dm τ d = 1) :
    ∫⁻ g : 𝔾, φ (p' g) * β g.val.det ∂nu d τ = ∫⁻ s, φ s ∂m := by
  have := sigmaFinite_mulHaar L
  have hm : Measurable fun g : 𝔾 => φ (p' g) * β g.val.det := (hφ.comp p'_cont.measurable).mul (hβ.comp meas_det)
  have hE : Measurable fun z : Γ × K => z.1.1 * E z.2 := (meas_val.comp measurable_fst).mul (E_meas.comp measurable_snd)
  have sw : ∀ F : 𝔾 → ℝ≥0∞, Measurable F → ∫⁻ s, ∫⁻ t, F (s.1 * E t) ∂dm τ d ∂m = ∫⁻ t, ∫⁻ s, F (s.1 * E t) ∂m ∂dm τ d := fun F hF =>
    lintegral_lintegral_swap (f := fun (s : Γ) t => F (s.1 * E t)) (hF.comp hE).aemeasurable
  have e := lintegral_const_mul (μ := dm τ d) (∫⁻ s, φ s ∂m) hβ
  rw [b1, mul_one] at e
  refine ((P _ hm).trans (sw _ hm)).trans (Eq.trans (lintegral_congr_ae ((ae_mulHaar_ne_zero L).mono fun t ht => ?_)) e)
  have h2 : Measurable fun s : Γ => φ (p' (s.1 * D (Units.mk0 t ht))) := hφ.comp (p'_cont.measurable.comp (meas_val.mul_const _))
  simp only [E_eq ht, det_D, Units.val_mk0]
  rw [lintegral_mul_const _ h2, conj L P hφ]
theorem left : m.IsMulLeftInvariant := ⟨fun s => by
  have := nuH L (n + 1)
  obtain ⟨β, hβ, b1⟩ := beta L
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have e1 := Q L P (hφ.comp (measurable_const_mul s)) hβ
  have e2 := Q L P hφ hβ
  rw [b1, mul_one] at e1 e2
  rw [lintegral_map hφ (measurable_const_mul s), ← e2, ← lintegral_mul_left_eq_self _ s.1]
  simp only [p_mul, det_l]
  exact e1.symm⟩
theorem right : m.IsMulRightInvariant := ⟨fun s => by
  have := nuR L (n + 1)
  obtain ⟨β, hβ, b1⟩ := beta L
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ (measurable_mul_const s), ← Q' L P hφ hβ b1, ← lintegral_mul_right_eq_self _ s.1]
  simp only [p'_mul, det_r]
  exact (Q' L P (hφ.comp (measurable_mul_const s)) hβ b1).symm⟩
theorem box {C : Set Γ} (hC : MeasurableSet C) {A : Set K} (hA : MeasurableSet A) :
    nu d τ (p ⁻¹' C ∩ (fun g : 𝔾 => g.val.det) ⁻¹' A) = m C * dm τ d A := by
  rw [← lintegral_indicator_one hC, ← lintegral_indicator_one hA, ← Q L P (measurable_one.indicator hC) (measurable_one.indicator hA),
    ← lintegral_indicator_one ((p_cont.measurable hC).inter (meas_det hA)), Set.inter_indicator_one]
  rfl
theorem haar : m.IsHaarMeasure := by
  have := nuH L (n + 1)
  have := L.haar
  have := left L P
  refine { lt_top_of_isCompact := fun C hC => ?_, open_pos := fun U hU ⟨s, hs⟩ h0 => ?_ }
  · have hA : IsCompact ((Units.val : Kˣ → K) ⁻¹' Metric.closedBall 1 (1 / 2)) :=
      Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_closedBall _ _) fun t ht => ⟨Units.mk0 t (by
        rintro rfl
        norm_num at ht), rfl⟩
    have h1 := ((hC.image continuous_subtype_val).mul (hA.image D_cont)).measure_lt_top (μ := nu d τ)
    have h2 := (box L P hC.measurableSet (measurableSet_closedBall (x := (1 : K)) (ε := 1 / 2))).symm.trans_lt
      (lt_of_le_of_lt (measure_mono fun g hg => by exact ⟨_, ⟨_, hg.1, rfl⟩, _, ⟨GeneralLinearGroup.det g, hg.2, rfl⟩, by simp [p]⟩) h1)
    exact ENNReal.lt_top_of_mul_ne_top_left h2.ne fun h => (Metric.measure_closedBall_pos τ (1 : K) (r := 1 / 2) (by norm_num)).ne' (ac τ d h)
  · have h2 := box L P hU.measurableSet .univ
    rw [h0, zero_mul, Set.preimage_univ, Set.inter_univ] at h2
    exact (hU.preimage p_cont).measure_ne_zero _ ⟨s.1, by rwa [Set.mem_preimage, p_val]⟩ h2
end
end sl

theorem sl (L : LF τ d Kp) (h1 : St_line τ d) (h2 : BigCellIntegrationFormula τ d n) : St_sl τ d n := by
  obtain ⟨m, _, hm⟩ := sl.ex (n := n) L
  have P : ∀ f : 𝔾 → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂nu d τ = ∫⁻ s, ∫⁻ t, f (s.1 * sl.E t) ∂dm τ d ∂m := fun f hf => by
    rw [h2 f hf, hm _ (sl.mE L hf)]
    refine lintegral_congr fun v => lintegral_congr fun y => ?_
    rw [sl.split L h1 (f := fun a => f (v * y * a)) (hf.comp (measurable_const_mul _))]
    simp only [mul_assoc]
  have := sl.haar L P
  have := sl.right L P
  refine ⟨m, inferInstance, inferInstance, GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.inv_of_right m, fun f hf => ⟨hm f hf, fun β hβ b1 => ?_⟩⟩
  have e := sl.Q L P (hf.comp meas_val) hβ
  rw [b1, mul_one] at e
  exact e.symm
end GeneralLinearForms.KunzeStein
