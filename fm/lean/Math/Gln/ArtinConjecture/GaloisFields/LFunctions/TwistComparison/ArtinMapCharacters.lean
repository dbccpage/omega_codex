import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.InvariantVector
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix
variable {x : LocalCorrespondence.LF}

theorem log_residue_card_ne_zero : Real.log (x.q : ℝ) ≠ 0 := (Real.log_pos q_gt_one).ne'

theorem clog_q : Complex.log (x.q : ℂ) = (Real.log (x.q : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (Nat.cast_nonneg _)]; push_cast; rfl

def uChar (x : LocalCorrespondence.LF) (θ : ℝ) : x.Kˣ →* ℂˣ where
  toFun y := ⟨Complex.exp (Complex.I * θ * (Real.log ‖(y : x.K)‖ / Real.log (x.q : ℝ) : ℝ)),
    Complex.exp (-(Complex.I * θ * (Real.log ‖(y : x.K)‖ / Real.log (x.q : ℝ) : ℝ))),
    by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
    by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]⟩
  map_one' := by ext; simp
  map_mul' := by
    intro y y'
    ext
    simp only [Units.val_mul, norm_mul]
    rw [Real.log_mul (norm_ne_zero_iff.mpr y.ne_zero) (norm_ne_zero_iff.mpr y'.ne_zero), ← Complex.exp_add]
    congr 1; push_cast; ring

theorem uChar_cont (θ : ℝ) : Continuous (uChar x θ) := by
  have hL : Continuous fun y : x.Kˣ => Real.log ‖(y : x.K)‖ / Real.log (x.q : ℝ) := by
    refine Continuous.div_const ?_ _
    exact Continuous.log (continuous_norm.comp Units.continuous_val) (fun y => norm_ne_zero_iff.mpr y.ne_zero)
  rw [Units.continuous_iff]
  constructor
  · exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hL))
  · exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hL)).neg)

theorem uChar_norm (θ : ℝ) (y : x.Kˣ) : ‖((uChar x θ y : ℂˣ) : ℂ)‖ = 1 := by
  show ‖Complex.exp (Complex.I * θ * (Real.log ‖(y : x.K)‖ / Real.log (x.q : ℝ) : ℝ))‖ = 1
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    mul_zero, sub_zero, zero_sub, Complex.mul_im, add_zero]
  simp

theorem pow_deg_factor {a : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt a) (β : ℂ) (hβ : β ≠ 0) :
    ∃ (υ : x.Kˣ →* ℂˣ) (t : ℝ), Continuous υ ∧ (∀ y, ‖(υ y : ℂ)‖ = 1) ∧
      ∀ w, β ^ LocalCorrespondence.LF.deg w = (υ (a x w) : ℂ) * LocalCorrespondence.LF.nrm (t : ℂ) w := by
  refine ⟨uChar x (Complex.arg β), Real.log ‖β‖ / Real.log (x.q : ℝ), uChar_cont _, uChar_norm _, fun w => ?_⟩
  have hn := ((hA x).2.1 w)
  have hq0 : (0 : ℝ) < x.q := lt_trans zero_lt_one q_gt_one
  have hlog : Real.log ‖((a x w : x.Kˣ) : x.K)‖ / Real.log (x.q : ℝ) = LocalCorrespondence.LF.deg w := by
    rw [hn, Real.log_zpow, mul_div_assoc, div_self log_residue_card_ne_zero, mul_one]
  show β ^ LocalCorrespondence.LF.deg w = Complex.exp (Complex.I * (Complex.arg β : ℝ) *
      (Real.log ‖((a x w : x.Kˣ) : x.K)‖ / Real.log (x.q : ℝ) : ℝ)) * LocalCorrespondence.LF.nrm (Real.log ‖β‖ / Real.log (x.q : ℝ) : ℝ) w
  rw [hlog]
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero q_ne_zero, clog_q]
  have hr : (0 : ℝ) < ‖β‖ := norm_pos_iff.mpr hβ
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I β]
  rw [mul_zpow, ← Complex.exp_int_mul]
  have : ((‖β‖ : ℝ) : ℂ) ^ LocalCorrespondence.LF.deg w = Complex.exp (LocalCorrespondence.LF.deg w * Real.log ‖β‖) := by
    rw [Complex.exp_int_mul]; congr 1
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  rw [this, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hl := log_residue_card_ne_zero (x := x)
  have hl' : Complex.log (x.q : ℂ) ≠ 0 := by rw [clog_q]; exact_mod_cast hl
  push_cast
  field_simp
  ring

theorem rank_one_character_zpow (c : WD x 1) (w : x.W) (k : ℤ) : ch c (w ^ k) = (ch c w) ^ k := by
  let u : x.W →* ℂˣ := { toFun := fun w => Units.mk0 (ch c w) (rank_one_character_ne_zero c w),
                          map_one' := by ext; simp [rank_one_character_one], map_mul' := by intro a b; ext; simp [rank_one_character_mul] }
  have := congrArg Units.val (map_zpow u w k)
  simpa [u] using this

theorem mat_eq_of_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem unr_decomp {a : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt a) (hWDa : ArtinGalois.EL.WDa) (hWDb : ArtinGalois.EL.WDb) (Φ : x.W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n k : ℕ} (φv : WD x n) (hunr : φv.Unr) (cη : WD x 1) (χη : x.Kˣ →* ℂˣ)
    (hχc : Continuous χη) (hχu : ∀ y, ‖(χη y : ℂ)‖ = 1) (hcη : ∀ w, ch cη w = χη (a x w))
    (P : WD x k) (hP : φv.IsTensorProductWD cη P) :
    ∃ cs : Fin k → WD x 1, (diagonalWeilDeligne cs).Iso P ∧ ∀ i, ∃ χu : x.Kˣ →* ℂˣ, Continuous χu ∧ (∀ y, ‖(χu y : ℂ)‖ = 1) ∧
      ∃ t : ℝ, ∀ w, ch (cs i) w = χu (a x w) * LocalCorrespondence.LF.nrm (t : ℂ) w := by
  obtain ⟨e, he, heN⟩ := isTensor_intertwines_kronecker hP
  have hφ1 : ∀ w, LocalCorrespondence.LF.deg w = 0 → φv.ρ w = 1 := by
    intro w hw
    apply mat_eq_of_mulVec
    intro u
    have : u ∈ φv.inv := by rw [hunr.2]; trivial
    rw [one_mulVec]; exact (mem_inv_iff φv u).mp this w hw
  have hPN : P.N = 0 := by
    apply mat_eq_of_mulVec
    intro g
    obtain ⟨f, rfl⟩ := e.surjective g
    rw [← heN f, hunr.1, one_dim_N cη]; simp
  have hPw : ∀ w, LocalCorrespondence.LF.deg w = 0 → P.ρ w = ch cη w • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    intro w hw
    apply mat_eq_of_mulVec
    intro g
    obtain ⟨f, rfl⟩ := e.surjective g
    rw [← he w f, hφ1 w hw, rho_one_dim cη w, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mulVec,
      one_mulVec, map_smul, Matrix.smul_mulVec, one_mulVec]
  have hab : ArtinGalois.Par.Abel P := by
    intro w w'
    let cm := w * w' * w⁻¹ * w'⁻¹
    have hcm : LocalCorrespondence.LF.deg cm = 0 := by simp only [cm, deg_mul, deg_inv]; ring
    have hch : ch cη cm = 1 := by
      simp only [cm, rank_one_character_mul, rank_one_character_inv]
      field_simp [rank_one_character_ne_zero cη w, rank_one_character_ne_zero cη w']
    have h1 : P.ρ cm = 1 := by rw [hPw cm hcm, hch, one_smul]
    have h2 : w * w' = cm * (w' * w) := by simp only [cm]; group
    rw [← map_mul, ← map_mul, h2, map_mul, h1, one_mul]
  obtain ⟨μ, hμo, hμtr⟩ := ((hWDb x).2.2.2.1 k P).mp hab
  choose cs hcsN hcstr using fun i => (hWDb x).1 (μ i) (hμo i)
  have hchcs : ∀ i w, ch (cs i) w = (μ i w : ℂ) := by intro i w; rw [← trace_eq_rank_one_character, hcstr i]
  have htr : P.tr = (diagonalWeilDeligne cs).tr := by
    rw [diagonal_weilDeligne_trace, hμtr]; funext w; simp [Finset.sum_apply, hcstr]
  obtain ⟨hkk, g, hg⟩ := (hWDa x).1 k k P (diagonalWeilDeligne cs) htr
  have hg' : ∀ w, P.ρ w * g.val = g.val * (diagonalWeilDeligne cs).ρ w := hg
  refine ⟨cs, ⟨g, by rw [hPN, diagonal_weilDeligne_monodromy]; simp, hg'⟩, fun i => ?_⟩
  have hdeg0 : ∀ w, LocalCorrespondence.LF.deg w = 0 → ch (cs i) w = ch cη w := by
    intro w hw
    have h := hg' w
    rw [hPw w hw, Matrix.smul_mul, Matrix.one_mul] at h
    have h2 : (diagonalWeilDeligne cs).ρ w = ch cη w • (1 : Matrix (Fin k) (Fin k) ℂ) := by
      have := congrArg (fun M => (g⁻¹ : GL (Fin k) ℂ).val * M) h
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
      exact this.symm
    have := congrFun (congrFun h2 i) i
    rw [diagonal_weilDeligne_rho, diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this
  have hall : ∀ w, ch (cs i) w = ch cη w * (ch cη Φ / ch (cs i) Φ) ^ LocalCorrespondence.LF.deg w := by
    intro w
    have hu : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
    have hsplit : w = (w * Φ ^ LocalCorrespondence.LF.deg w) * Φ ^ (-LocalCorrespondence.LF.deg w) := by group
    have e1 := hdeg0 _ hu
    conv_lhs => rw [hsplit]
    rw [rank_one_character_mul, rank_one_character_zpow, e1, rank_one_character_mul, rank_one_character_zpow, div_zpow, _root_.zpow_neg, div_eq_mul_inv]
    ring
  have hβ : ch cη Φ / ch (cs i) Φ ≠ 0 := div_ne_zero (rank_one_character_ne_zero _ _) (rank_one_character_ne_zero _ _)
  obtain ⟨υ, t, hυc, hυu, hυ⟩ := pow_deg_factor (x := x) hA _ hβ
  refine ⟨χη * υ, hχc.mul hυc, fun y => ?_, t, fun w => ?_⟩
  · simp [hχu, hυu]
  · rw [hall, hcη, hυ]; simp only [MonoidHom.mul_apply, Units.val_mul]; ring
