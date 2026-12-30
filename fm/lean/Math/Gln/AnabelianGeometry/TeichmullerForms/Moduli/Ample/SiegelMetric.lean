import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.Curvature
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Lines
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Metric

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Filter Topology Matrix Asymptotics Siegel
open Hecke (analyticAt_mul analyticAt_matrix)
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder ContDiff

section trace
variable {n : Type} [Fintype n] {S T Y Y' : Matrix n n ℂ}

def hilbertSchmidt (T : Matrix n n ℂ) : ℝ := (Tᴴ * T).trace.re

theorem hilbertSchmidt_eq (T : Matrix n n ℂ) : hilbertSchmidt T = ∑ j, ∑ i, ‖T i j‖ ^ 2 := by
  simp [hilbertSchmidt, trace, mul_apply, Complex.sq_norm, Complex.normSq_apply]

theorem hilbertSchmidt_nonneg (T : Matrix n n ℂ) : 0 ≤ hilbertSchmidt T := by
  rw [hilbertSchmidt_eq]; positivity

theorem hilbertSchmidt_smul (c : ℂ) : hilbertSchmidt (c • T) = ‖c‖ ^ 2 * hilbertSchmidt T := by
  simp [hilbertSchmidt_eq, mul_pow, Finset.mul_sum]

theorem two_mul_trace_le (S T : Matrix n n ℂ) :
    2 * (Sᴴ * T).trace.re ≤ hilbertSchmidt S + hilbertSchmidt T := by
  have h := hilbertSchmidt_nonneg (S - T)
  have e := congrArg Complex.re (trace_conjTranspose (Sᴴ * T))
  simp only [hilbertSchmidt, conjTranspose_sub, mul_sub, sub_mul, trace_sub, Complex.sub_re,
    conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_re] at *
  linarith

theorem trace_sq_le (T : Matrix n n ℂ) : T.trace.re ^ 2 ≤ Fintype.card n * hilbertSchmidt T := by
  rw [trace, Complex.re_sum, hilbertSchmidt_eq]
  refine sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity))
  exact le_trans (sq_le_sq.2 (by simpa using Complex.abs_re_le_norm (T j j)))
    (Finset.single_le_sum (f := fun i => ‖T i j‖ ^ 2) (fun _ _ => by positivity) hj)

theorem trace_conj_le (h : Y ≤ Y') (T : Matrix n n ℂ) : (Tᴴ * Y * T).trace.re ≤ (Tᴴ * Y' * T).trace.re := by
  simpa [mul_sub, sub_mul] using ((le_iff.1 h).conjTranspose_mul_mul_same T).trace_nonneg.1

variable [DecidableEq n]

def traceForm (Y S T : Matrix n n ℂ) : ℂ := (Sᴴ * Y⁻¹ * T * Y⁻¹).trace

theorem traceForm_one : traceForm 1 S T = (Sᴴ * T).trace := by simp [traceForm]

theorem traceForm_conj {L R : Matrix n n ℂ} (h : IsUnit Y'.det) (hL : L * Y * Lᴴ = Y')
    (hR : Rᴴ * Y * R = Y') : traceForm Y' (L * S * R) (L * T * R) = traceForm Y S T := by
  have e {L R} (e : L * Y * R = Y') : Y⁻¹ = R * Y'⁻¹ * L := inv_eq_right_inv <| by
    rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, ← mul_assoc, e, mul_nonsing_inv _ h]
  rw [traceForm, traceForm]
  nth_rw 1 [e hL, e hR]
  simp only [conjTranspose_mul, mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]

theorem traceForm_pos (hY : Y.PosDef) (hT : T ≠ 0) : 0 < traceForm Y T T := by
  obtain ⟨R, hR⟩ := exists_conj_eq_one hY
  have hu : IsUnit R := .of_mul_eq_one_right _ hR
  rw [← traceForm_conj (L := Rᴴ) (by simp) (by simpa) hR, traceForm_one]
  refine (posSemidef_conjTranspose_mul_self _).trace_nonneg.lt_of_ne' ?_
  rwa [Ne, trace_conjTranspose_mul_self_eq_zero_iff, hu.mul_left_eq_zero,
    ((isUnit_conjTranspose R).2 hu).mul_right_eq_zero]

theorem add_le_inv (hY : Y.PosDef) {M : Matrix n n ℂ} (h : M * (Y + S * Sᴴ) * Mᴴ = 1) :
    Mᴴ * M + (Sᴴ * Mᴴ * M)ᴴ * (Sᴴ * Mᴴ * M) ≤ Y⁻¹ := by
  have e := congrArg (Mᴴ * · * M) h
  have hu := hY.det_pos.ne'.isUnit
  rw [le_iff]
  convert hY.posSemidef.conjTranspose_mul_mul_same (Y⁻¹ - Mᴴ * M) using 1
  simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose, hY.inv.1.eq, mul_add,
    add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, mul_nonsing_inv _ hu,
    nonsing_inv_mul _ hu] at e ⊢
  rw [eq_sub_of_add_eq e]
  abel

theorem le_traceForm (hY : Y.PosDef) (e : Y = 1 + S + Sᴴ) {M : Matrix n n ℂ} (h : M * (1 + S) = 1)
    (T : Matrix n n ℂ) :
    hilbertSchmidt (M * T * M) + hilbertSchmidt (Sᴴ * Mᴴ * M * T * M) ≤ (traceForm Y T T).re := by
  have h₁ := add_le_inv (S := S) (M := M) hY <| by
    calc _ = M * (1 + S) * (M * (1 + S))ᴴ := by simp [e]; noncomm_ring
      _ = 1 := by simp [h]
  have h₂ := add_le_inv (S := Sᴴ) (M := Mᴴ) hY <| by
    calc _ = ((1 + S) * M)ᴴ * ((1 + S) * M) := by simp [e]; noncomm_ring
      _ = 1 := by simp [mul_eq_one_comm.1 h]
  replace h₂ := (le_add_of_nonneg_right (posSemidef_conjTranspose_mul_self _).nonneg).trans h₂
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1
    (hY.inv.posSemidef.conjTranspose_mul_mul_same T).nonneg
  replace h₂ := trace_conj_le h₂ R
  simp only [trace_mul_cycle Rᴴ] at h₂
  rw [← star_eq_conjTranspose R, ← hR, ← mul_assoc, trace_mul_comm] at h₂
  refine le_trans ?_ h₂
  simpa [hilbertSchmidt, mul_add, add_mul, mul_assoc] using trace_conj_le h₁ (T * M)

end trace

section gram
variable {d n : Type} [Fintype n] [DecidableEq n]

def traceGram (Y : Matrix n n ℂ) (S T : d → Matrix n n ℂ) : Matrix d d ℂ :=
  of fun i j => traceForm Y (S i) (T j)

variable [Fintype d]

theorem dotProduct_traceGram (Y : Matrix n n ℂ) (S T : d → Matrix n n ℂ) (x y : d → ℂ) :
    star x ⬝ᵥ traceGram Y S T *ᵥ y = traceForm Y (∑ i, x i • S i) (∑ i, y i • T i) := by
  simp only [traceForm, conjTranspose_sum, Finset.sum_mul, trace_sum]
  simp [dotProduct, mulVec, traceGram, traceForm, Finset.mul_sum, Finset.sum_mul, mul_comm (y _), mul_assoc]

theorem posSemidef_traceGram {Y : Matrix n n ℂ} (hY : Y.PosDef) (T : d → Matrix n n ℂ) :
    (traceGram Y T T).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (.ext fun i j => ?_) fun x => ?_
  · simp only [traceGram, of_apply, traceForm, ← trace_conjTranspose, conjTranspose_mul, hY.inv.1.eq]
    rw [trace_mul_comm]
    simp [mul_assoc]
  · rw [dotProduct_traceGram]
    by_cases h : ∑ i, x i • T i = 0
    · simp [h, traceForm]
    · exact (traceForm_pos hY h).le

theorem isNegative_traceGram {Y S : ℂ → Matrix n n ℂ} {T : ℂ → d → Matrix n n ℂ} {v : d → ℂ} {c : ℂ}
    (hS : AnalyticAt ℂ S 0) (hT : ∀ i, AnalyticAt ℂ (T · i) 0) (hv : S 0 = c • ∑ i, v i • T 0 i)
    (hY : ∀ᶠ s in 𝓝 0, (Y s).PosDef ∧ Y s = Y 0 + s • S s + (s • S s)ᴴ) :
    IsNegative (fun s => traceGram (Y s) (T s) (T s)) v
      (‖c‖ ^ 2 * (realForm (traceGram (Y 0) (T 0) (T 0)) v v ^ 2 / (Fintype.card n + 1))) := by
  have hconj (L R : Matrix n n ℂ) (T : d → Matrix n n ℂ) (x : d → ℂ) :
      ∑ i, x i • (L * T i * R) = L * (∑ i, x i • T i) * R := by simp [Finset.mul_sum, Finset.sum_mul]
  wlog h₁ : Y 0 = 1 generalizing Y S T
  · obtain ⟨R, hR⟩ := exists_conj_eq_one hY.self_of_nhds.1
    have hp {Y : Matrix n n ℂ} (h : Y.PosDef) : (Rᴴ * Y * R).PosDef :=
      (IsUnit.posDef_star_left_conjugate_iff (.of_mul_eq_one_right _ hR)).2 h
    have ha {S : ℂ → Matrix n n ℂ} (h : AnalyticAt ℂ S 0) : AnalyticAt ℂ (Rᴴ * S · * R) 0 :=
      analyticAt_mul (analyticAt_mul analyticAt_const h) analyticAt_const
    have e : ∀ᶠ s in 𝓝 0, traceGram (Rᴴ * Y s * R) (Rᴴ * T s · * R) (Rᴴ * T s · * R) =
        traceGram (Y s) (T s) (T s) :=
      hY.mono fun s h => Matrix.ext fun i j => traceForm_conj (hp h.1).det_pos.ne'.isUnit (by simp) rfl
    rw [← e.self_of_nhds]
    exact (this (Y := (Rᴴ * Y · * R)) (T := fun s i => Rᴴ * T s i * R) (ha hS) (fun i => ha (hT i))
      (by simp [hconj, hv]) (hY.mono fun s h => ⟨hp h.1, by simp [h.2, mul_add, add_mul, mul_assoc]⟩)
      hR).congr e
  have hN : AnalyticAt ℂ (fun s => 1 + s • S s) 0 := analyticAt_const.add (analyticAt_id.smul hS)
  let M s := (1 + s • S s)⁻¹
  have hM : AnalyticAt ℂ M 0 := Hecke.analyticAt_inv hN (by simp)
  have M₀ : M 0 = 1 := by simp [M]
  refine ⟨fun s => traceGram 1 (T 0) fun i => M s * T s i * M s,
    fun s => hilbertSchmidt ((S s)ᴴ * (M s)ᴴ * M s * (∑ i, v i • T s i) * M s),
    analyticAt_matrix.2 fun i j => ?_, by simp [M₀, h₁], ?_, ?_, ?_⟩
  · simp only [traceGram, of_apply, traceForm_one]
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_matrix.1
      (analyticAt_mul analyticAt_const (analyticAt_mul (analyticAt_mul hM (hT j)) hM)) k k
  · have hc : Continuous (hilbertSchmidt (n := n)) := by unfold hilbertSchmidt; fun_prop
    have hM : ContinuousAt M 0 := hM.continuousAt
    have hS : ContinuousAt S 0 := hS.continuousAt
    exact hc.continuousAt.comp ((((hS.star.mul hM.star).mul hM).mul
      (tendsto_finsetSum _ fun i _ => (hT i).continuousAt.const_smul (v i))).mul hM)
  · simp only [M₀, hv, h₁, realForm, dotProduct_traceGram, traceForm_one, conjTranspose_one, mul_one,
      conjTranspose_smul, smul_mul_assoc, hilbertSchmidt_smul, norm_star]
    generalize (∑ i, v i • T 0 i)ᴴ * ∑ i, v i • T 0 i = K
    gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith [trace_sq_le K, hilbertSchmidt_nonneg K]
  filter_upwards [hY, (Hecke.analyticAt_det hN).continuousAt.eventually_ne (y := 0) (by simp)]
    with s hY hs y
  simp only [realForm, dotProduct_traceGram, h₁, traceForm_one, hconj]
  have k₁ (x : d → ℂ) := le_traceForm (M := M s) hY.1 (h₁ ▸ hY.2) (nonsing_inv_mul _ hs.isUnit)
    (∑ i, x i • T s i)
  have k₂ (x : d → ℂ) := two_mul_trace_le (∑ i, y i • T 0 i) (M s * (∑ i, x i • T s i) * M s)
  rw [hilbertSchmidt] at k₂
  refine ⟨fun x => by linarith [le_of_add_le_of_nonneg_left (k₁ x) (hilbertSchmidt_nonneg _), k₂ x], ?_⟩
  simp only [conjTranspose_smul, smul_mul_assoc, hilbertSchmidt_smul, norm_star] at k₁
  linarith [k₁ v, k₂ v]

end gram

section smooth
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n] {a : E}
  {k : WithTop ℕ∞} {A : E → Matrix n n ℂ}

theorem contDiffAt_det (hA : ∀ i j, ContDiffAt ℝ k (A · i j) a) : ContDiffAt ℝ k (fun x => (A x).det) a := by
  simp only [det_apply']
  exact .sum fun _ _ => contDiffAt_const.mul (contDiffAt_prod fun _ _ => hA _ _)

theorem contDiffAt_inv_apply (hA : ∀ i j, ContDiffAt ℝ k (A · i j) a) (h : (A a).det ≠ 0) (i j : n) :
    ContDiffAt ℝ k (fun x => (A x)⁻¹ i j) a := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiffAt_det hA).inv h).mul (contDiffAt_det fun l m => ?_)
  by_cases hl : l = j
  · simpa [updateRow_apply, hl] using contDiffAt_const
  · simpa [updateRow_apply, hl] using hA l m

end smooth

variable {d g : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ} {τ τ' : (Fin d → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {a : Fin d → ℂ}

def imPart (σ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (σ.map Complex.im).map Complex.ofRealHom

theorem posDef_imPart (h : σ ∈ upperHalfSpace _) : (imPart σ).PosDef := Theta.posDef_map_ofReal.2 h.2

def siegelLengthSq (σ T : Matrix (Fin g) (Fin g) ℂ) : ℝ := (g + 1 : ℝ)⁻¹ * (traceForm (imPart σ) T T).re

theorem continuousAt_siegelLengthSq (h : σ ∈ upperHalfSpace _) (T : Matrix (Fin g) (Fin g) ℂ) :
    ContinuousAt (fun q : _ × _ => siegelLengthSq q.1 q.2) (σ, T) := by
  have hi : ContinuousAt (fun σ => (imPart σ)⁻¹) σ :=
    (Hecke.analyticAt_inv analyticAt_id (posDef_imPart h).det_pos.ne').continuousAt.comp (f := imPart)
      ((continuous_id.matrix_map Complex.continuous_im).matrix_map Complex.continuous_ofReal).continuousAt
  have hc : Continuous fun q : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ =>
      (g + 1 : ℝ)⁻¹ * (q.2ᴴ * q.1 * q.2 * q.1).trace.re := by fun_prop
  simpa [Function.comp_def, siegelLengthSq, traceForm] using
    hc.continuousAt.comp (hi.prodMap' (continuousAt_id (x := T)))

theorem isTheta_siegelLengthSq {I : Type*} {l : Filter I} {ρ : I → Matrix (Fin g) (Fin g) ℂ}
    (h : σ ∈ upperHalfSpace _) (hρ : Tendsto ρ l (𝓝 σ)) (T : I → Matrix (Fin g) (Fin g) ℂ) :
    (fun i => siegelLengthSq (ρ i) (T i)) =Θ[l] fun i => ‖T i‖ ^ 2 := by
  have hc (T) := (continuousAt_siegelLengthSq h T).norm
  have : ProperSpace (Matrix (Fin g) (Fin g) ℂ) := FiniteDimensional.proper ℂ _
  have hK := isCompact_sphere (0 : Matrix (Fin g) (Fin g) ℂ) 1
  have hσ : Continuous fun T => ‖siegelLengthSq σ T‖ :=
    continuous_iff_continuousAt.2 fun T => by
      simpa only [Function.comp_def] using (hc T).comp (Continuous.prodMk_right σ).continuousAt
  obtain ⟨c, hc₀, hle⟩ := hK.exists_forall_le' (a := 0) hσ.continuousOn fun T hT => norm_pos_iff.2 <|
    mul_ne_zero (by positivity) (traceForm_pos (posDef_imPart h) (by rintro rfl; simp at hT)).1.ne'
  obtain ⟨C, hC⟩ := hK.bddAbove_image hσ.continuousOn
  have key : ∀ᶠ ρ in 𝓝 σ, ∀ T, c / 2 * ‖T‖ ^ 2 ≤ ‖siegelLengthSq ρ T‖ ∧
      ‖siegelLengthSq ρ T‖ ≤ (C + 1) * ‖T‖ ^ 2 := by
    filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := σ)
      (P := fun ρ T => ‖siegelLengthSq ρ T‖ ∈ Set.Icc (c / 2) (C + 1)) fun T hT => hc T <|
        Icc_mem_nhds ((half_lt_self hc₀).trans_le (hle T hT)) ((hC ⟨T, hT, rfl⟩).trans_lt (lt_add_one C))]
      with ρ hρ T
    rcases eq_or_ne T 0 with rfl | hT
    · simp [siegelLengthSq, traceForm]
    have hn := norm_pos_iff.2 hT
    have e : ‖siegelLengthSq ρ (‖T‖⁻¹ • T)‖ = ‖siegelLengthSq ρ T‖ / ‖T‖ ^ 2 := by
      simp [siegelLengthSq, traceForm, -Complex.real_smul, Complex.smul_re]
      ring
    have := hρ (‖T‖⁻¹ • T) (by simp [norm_smul, hn.ne'])
    rwa [e, Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at this
  exact ⟨.of_bound (C + 1) ((hρ.eventually key).mono fun i h => by simpa using (h (T i)).2),
    isBigO_iff''.2 ⟨c / 2, half_pos hc₀, (hρ.eventually key).mono fun i h => by simpa using (h (T i)).1⟩⟩

def siegelMetric (τ : (Fin d → ℂ) → Matrix (Fin g) (Fin g) ℂ) (a : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (g + 1 : ℝ)⁻¹ • traceGram (imPart (τ a)) (fun i => fderiv ℂ τ a (Pi.single i 1))
    fun i => fderiv ℂ τ a (Pi.single i 1)

theorem sum_smul_fderiv {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (f : (Fin d → ℂ) → V) (v : Fin d → ℂ) : ∑ i, v i • fderiv ℂ f a (Pi.single i 1) = fderiv ℂ f a v := by
  simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']

theorem realForm_siegelMetric (v : Fin d → ℂ) :
    realForm (siegelMetric τ a) v v = siegelLengthSq (τ a) (fderiv ℂ τ a v) := by
  rw [siegelMetric, realForm_smul, realForm, dotProduct_traceGram, sum_smul_fderiv, siegelLengthSq]

theorem posSemidef_siegelMetric (h : τ a ∈ upperHalfSpace _) : (siegelMetric τ a).PosSemidef :=
  (posSemidef_traceGram (posDef_imPart h) _).smul (by positivity)

theorem siegelMetric_congr (h : τ =ᶠ[𝓝 a] τ') : siegelMetric τ a = siegelMetric τ' a := by
  rw [siegelMetric, siegelMetric, h.fderiv_eq, h.self_of_nhds]

theorem contDiffAt_fderiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : (Fin d → ℂ) → V} (h : ContDiffAt ℂ ∞ f a) (v : Fin d → ℂ) : ContDiffAt ℂ ∞ (fderiv ℂ f · v) a :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem tendsto_line (a v : Fin d → ℂ) : Tendsto (fun s : ℂ => a + s • v) (𝓝 0) (𝓝 a) :=
  Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem analyticAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : (Fin d → ℂ) → V} (h : ContDiffAt ℂ ∞ f a) (v : Fin d → ℂ) :
    AnalyticAt ℂ (fun s : ℂ => f (a + s • v)) 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 <|
    ((tendsto_line a v).eventually ((contDiffAt_infty.1 h 1).eventually (by simp))).mono fun s h =>
      (h.differentiableAt (by simp)).comp s (by fun_prop)

variable (hτ : ContDiffAt ℂ ∞ τ a) (h : ∀ᶠ b in 𝓝 a, τ b ∈ upperHalfSpace _)
include hτ h

theorem contDiffAt_siegelMetric (i j : Fin d) : ContDiffAt ℝ ∞ (siegelMetric τ · i j) a := by
  have hs {A : _ → Matrix (Fin g) (Fin g) ℂ} (h : ContDiffAt ℂ ∞ A a) (l m) : ContDiffAt ℝ ∞ (A · l m) a :=
    (contDiffAt_pi.1 (contDiffAt_pi.1 h l) m).restrict_scalars ℝ
  have hY := contDiffAt_inv_apply (A := fun b => imPart (τ b))
    (fun l m => (hs hτ l m).continuousLinearMap_comp (Complex.ofRealCLM.comp Complex.imCLM))
    (posDef_imPart h.self_of_nhds).det_pos.ne'
  have hT (v) := hs (contDiffAt_fderiv_apply hτ v)
  simp only [siegelMetric, Matrix.smul_apply, traceGram, of_apply, traceForm, trace, diag, mul_apply]
  exact .const_smul _ <| .sum fun _ _ => .sum fun _ _ => .mul (.sum fun _ _ => .mul (.sum fun _ _ =>
    .mul (Complex.conjCLE.contDiff.comp_contDiffAt _ (hT _ _ _)) (hY _ _)) (hT _ _ _)) (hY _ _)

theorem siegelMetric_act (γ : SiegelZilberPink.Sp g) : siegelMetric (fun b => SiegelZilberPink.act γ.1 (τ b)) a = siegelMetric τ a := by
  have h₀ := h.self_of_nhds
  have hd (v) : fderiv ℂ τ a v =
      (denom γ.1 (τ a))ᵀ * fderiv ℂ (fun b => SiegelZilberPink.act γ.1 (τ b)) a v * denom γ.1 (τ a) := by
    have hs {τ : _ → Matrix (Fin g) (Fin g) ℂ} (h : ContDiffAt ℂ ∞ τ a) :
        Tendsto (fun s : ℂ => s⁻¹ • (τ (a + s • v) - τ a)) (𝓝[≠] 0) (𝓝 (fderiv ℂ τ a v)) :=
      ((h.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    have hl := (tendsto_line a v).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hc : Continuous (denom γ.1) := by unfold denom; fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq (hs hτ)
      (((hs ((Hecke.analyticAt_act γ h₀).contDiffAt.comp a hτ)).const_mul _).mul
        ((hc.tendsto _).comp (hτ.continuousAt.tendsto.comp hl))) ((hl.eventually h).mono fun s h => ?_)
    have e := Hecke.Lines.den_mul_num_sub γ (τ a) (τ (a + s • v))
    rw [← Hecke.Lines.act_mul_den γ h, ← Hecke.Lines.act_mul_den γ h₀, transpose_mul,
      (Hecke.act_mem γ h₀).1.eq, h₀.1.eq, ← mul_assoc, ← sub_mul, ← mul_sub] at e
    simp only [mul_smul_comm, smul_mul_assoc, ← e]
    rfl
  have hY : (denom γ.1 (τ a))ᴴ * imPart (SiegelZilberPink.act γ.1 (τ a)) * denom γ.1 (τ a) = imPart (τ a) :=
    (Theta.moebius_spec γ.2 h₀).2.2.2
  have ht {σ : Matrix (Fin g) (Fin g) ℂ} (h : σ.IsSymm) : (imPart σ)ᵀ = imPart σ := (h.map _).map _
  simp only [siegelMetric, hd]
  refine congrArg _ (Matrix.ext fun i j => .symm (traceForm_conj (posDef_imPart h₀).det_pos.ne'.isUnit ?_ hY))
  rw [← ht h₀.1, ← hY, transpose_mul, transpose_mul, ht (Hecke.act_mem γ h₀).1, mul_assoc]
  rfl

theorem isNegative_siegelMetric (v : Fin d → ℂ) :
    IsNegative (fun s => siegelMetric τ (a + s • v)) v (realForm (siegelMetric τ a) v v ^ 2 / 4) := by
  have := (isNegative_traceGram (Y := fun s => imPart (τ (a + s • v))) (v := v) (c := -.I / 2)
    (S := fun s => (-Complex.I / 2) • dslope (fun s : ℂ => τ (a + s • v)) 0 s)
    (T := fun s i => fderiv ℂ τ (a + s • v) (Pi.single i 1))
    (analyticAt_const.fun_smul (analyticAt_line hτ v).choose_spec.has_fpower_series_dslope_fslope.analyticAt)
    (fun i => analyticAt_line (contDiffAt_fderiv_apply hτ _) v) ?_ ?_).smul
      (a := (g + 1 : ℝ)⁻¹) (by positivity)
  · convert! this using 1
    simp [siegelMetric, realForm_smul]
    field_simp
    ring
  · rw [sum_smul_fderiv, zero_smul, add_zero, dslope_same]
    exact congrArg _ (hτ.differentiableAt (by simp)).lineDeriv_eq_fderiv
  filter_upwards [(tendsto_line a v).eventually h] with s hs
  have e := sub_smul_dslope (fun s : ℂ => τ (a + s • v)) 0 s
  rw [sub_zero] at e
  rw [smul_comm s, e]
  refine ⟨posDef_imPart hs, Matrix.ext fun i j => Complex.ext ?_ ?_⟩ <;>
    simp [imPart, hs.1.apply i j, h.self_of_nhds.1.apply i j] <;> ring

end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
