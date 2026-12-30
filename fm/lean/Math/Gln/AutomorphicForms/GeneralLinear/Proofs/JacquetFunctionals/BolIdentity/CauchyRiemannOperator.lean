import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

def db (F : ℂ → ℂ) (w : ℂ) : ℂ := (fderiv ℝ F w 1 + I * fderiv ℝ F w I) / 2
def SO (Ω : Set ℂ) (G : ℂ → ℂ) : Prop := ∀ w ∈ Ω, ContDiffAt ℝ ∞ G w

variable {Ω : Set ℂ} {G H F : ℂ → ℂ} {w : ℂ}

theorem dbar_eq_of_hasFDerivAt {A : ℂ →L[ℝ] ℂ} (h : HasFDerivAt G A w) : db G w = (A 1 + I * A I) / 2 := by rw [db, h.fderiv]

theorem SO.diff (h : SO Ω G) (hw : w ∈ Ω) : DifferentiableAt ℝ G w := (h w hw).differentiableAt (by simp)

theorem SO.d1 (h : SO Ω G) : SO Ω (db G) := by
  intro w hw
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ G) w := (h w hw).fderiv_right (by simp)
  exact ((h1.clm_apply contDiffAt_const).add (contDiffAt_const.mul (h1.clm_apply contDiffAt_const))).div_const 2

theorem SO.it (h : SO Ω G) (j : ℕ) : SO Ω (db^[j] G) := by
  induction j generalizing G with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih h.d1

theorem SO.add (h : SO Ω G) (h' : SO Ω H) : SO Ω (fun w => G w + H w) := fun w hw => (h w hw).add (h' w hw)
theorem SO.mul (h : SO Ω G) (h' : SO Ω H) : SO Ω (fun w => G w * H w) := fun w hw => (h w hw).mul (h' w hw)
theorem SO.const (a : ℂ) : SO Ω (fun _ => a) := fun _ _ => contDiffAt_const

theorem db_eqOn_congr (hΩ : IsOpen Ω) (h : Set.EqOn G H Ω) : Set.EqOn (db G) (db H) Ω := by
  intro w hw
  have : G =ᶠ[𝓝 w] H := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) h
  simp only [db, this.fderiv_eq]

theorem iterate_db_eqOn_congr (hΩ : IsOpen Ω) (h : Set.EqOn G H Ω) (j : ℕ) : Set.EqOn (db^[j] G) (db^[j] H) Ω := by
  induction j generalizing G H with
  | zero => exact h
  | succ j ih => simp only [Function.iterate_succ_apply]; exact ih (db_eqOn_congr hΩ h)

theorem dbar_add₂ (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) : db (fun w => G w + H w) w = db G w + db H w := by
  have h2 : db (fun w => G w + H w) w = _ := dbar_eq_of_hasFDerivAt (hG.hasFDerivAt.add hH.hasFDerivAt)
  rw [h2]
  simp only [db, ContinuousLinearMap.add_apply]; ring

theorem db_mul_leibniz (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) : db (fun w => G w * H w) w = db G w * H w + G w * db H w := by
  have h2 : db (fun w => G w * H w) w = _ := dbar_eq_of_hasFDerivAt (hG.hasFDerivAt.mul hH.hasFDerivAt)
  rw [h2]
  simp only [db, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem iterate_dbar_add_eqOn (hΩ : IsOpen Ω) (hG : SO Ω G) (hH : SO Ω H) (j : ℕ) :
    Set.EqOn (db^[j] (fun w => G w + H w)) (fun w => db^[j] G w + db^[j] H w) Ω := by
  induction j generalizing G H with
  | zero => intro w _; rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply]
    exact (iterate_db_eqOn_congr hΩ (fun w hw => dbar_add₂ (hG.diff hw) (hH.diff hw)) j).trans (ih hG.d1 hH.d1)

theorem iterate_dbar_holomorphic_mul_eqOn (hΩ : IsOpen Ω) {h : ℂ → ℂ} (hh : SO Ω h) (h0 : ∀ w ∈ Ω, db h w = 0) (hG : SO Ω G) (j : ℕ) :
    Set.EqOn (db^[j] (fun w => h w * G w)) (fun w => h w * db^[j] G w) Ω := by
  induction j generalizing G with
  | zero => intro w _; rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply]
    refine (iterate_db_eqOn_congr hΩ (H := fun w => h w * db G w) (fun w hw => ?_) j).trans (ih hG.d1)
    rw [db_mul_leibniz (hh.diff hw) (hG.diff hw), h0 w hw]; ring

theorem dbar_const₂ (a : ℂ) (w : ℂ) : db (fun _ => a) w = 0 := by
  rw [dbar_eq_of_hasFDerivAt (hasFDerivAt_const a w)]; simp

theorem iterate_db_succ_mul_eqOn (hΩ : IsOpen Ω) {cb : ℂ → ℂ} {ζ : ℂ} (hc : SO Ω cb) (h0 : ∀ w ∈ Ω, db cb w = ζ) (hG : SO Ω G) (j : ℕ) :
    Set.EqOn (db^[j + 1] (fun w => cb w * G w)) (fun w => cb w * db^[j + 1] G w + (j + 1) * ζ * db^[j] G w) Ω := by
  have h1 : ∀ {G : ℂ → ℂ}, SO Ω G → Set.EqOn (db (fun w => cb w * G w)) (fun w => (fun _ => ζ) w * G w + cb w * db G w) Ω := by
    intro G hG w hw
    rw [db_mul_leibniz (hc.diff hw) (hG.diff hw), h0 w hw]
  induction j generalizing G with
  | zero =>
    intro w hw
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [h1 hG hw]; push_cast; ring
  | succ j ih =>
    intro w hw
    rw [Function.iterate_succ_apply, iterate_db_eqOn_congr hΩ (h1 hG) (j + 1) hw,
      iterate_dbar_add_eqOn hΩ ((SO.const ζ).mul hG) (hc.mul hG.d1) (j + 1) hw]
    beta_reduce
    rw [ih hG.d1 hw,
      iterate_dbar_holomorphic_mul_eqOn hΩ (SO.const ζ) (fun w _ => dbar_const₂ ζ w) hG (j + 1) hw]
    simp only [← Function.iterate_succ_apply (f := db)]
    push_cast; ring

theorem clm_dec (A : ℂ →L[ℝ] ℂ) (μ : ℂ) : A μ = μ.re * A 1 + μ.im * A I := by
  have : μ = μ.re • (1 : ℂ) + μ.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]; simp

theorem db_comp_holomorphic {m : ℂ → ℂ} {m' : ℂ} (hm : HasDerivAt m m' w) (hF : DifferentiableAt ℝ F (m w)) :
    db (fun w => F (m w)) w = conj m' * db F (m w) := by
  have h1 := hF.hasFDerivAt.comp w (hm.hasFDerivAt.restrictScalars ℝ)
  have h2 : db (fun w => F (m w)) w = _ := dbar_eq_of_hasFDerivAt h1
  rw [h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul, db]
  rw [clm_dec _ m', clm_dec _ (I * m')]
  have : conj m' = m'.re - m'.im * I := by apply Complex.ext <;> simp
  rw [this]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  push_cast
  linear_combination (m'.im * fderiv ℝ F (m w) I / 2) * Complex.I_sq

theorem db_eq_zero_of_hasDerivAt {h : ℂ → ℂ} {h' : ℂ} (hh : HasDerivAt h h' w) : db h w = 0 := by
  rw [dbar_eq_of_hasFDerivAt (hh.hasFDerivAt.restrictScalars ℝ)]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  linear_combination (h' / 2) * Complex.I_sq

theorem db_conj_of_hasDerivAt {h : ℂ → ℂ} {h' : ℂ} (hh : HasDerivAt h h' w) : db (fun w => conj (h w)) w = conj h' := by
  have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := h w)).comp w (hh.hasFDerivAt.restrictScalars ℝ)
  have h2 : db (fun w => conj (h w)) w = _ := dbar_eq_of_hasFDerivAt h1
  rw [h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_I]
  linear_combination (-conj h' / 2) * Complex.I_sq

end GeneralLinearForms.Proofs₂.BolIdentity
