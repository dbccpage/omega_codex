import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.ThreeSteps

open Filter Topology Matrix Fintype NumberField
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.LC
open AbcFoundations HCone Tower Tower.Sight

theorem card_le_B {L P : Type} [Field L] [NumberField L] [Fintype P] {σ : P → L →+* ℂ} (h : Places σ) :
    card P ≤ card (B L) := by
  have : Function.Injective σ := fun a b e => h.2 (by simp only [e])
  refine (card_le_of_injective σ this).trans ?_
  rw [Embeddings.card, Module.finrank_eq_card_basis (integralBasis L)]

structure Pre (T : Tower) : Type 1 where
  P : ℕ → Type
  [fin : ∀ j, Fintype (P j)]
  σ : ∀ j, P j → T.L j →+* ℂ
  places : ∀ j, Places (σ j)
  r : ℕ → ℝ
  et : ℕ → ℝ
  hr : ∀ j, 1 ≤ r j
  het : ∀ j, 1 ≤ et j
  pos : ∀ j, 0 < card (P j)
  C : ℝ
  hC : 0 ≤ C
  hlog : ∀ j, Real.log (2 * card (T.G j × B (T.L j)) + 2) ≤ C * et j
  lim : Tendsto (fun j => et j * card (B (T.L j)) / (r j * card (P j))) T.U (𝓝 0)
attribute [instance] Pre.fin

variable {T : Tower} (Q : Pre T)

theorem Pre.to0 {f : ℕ → ℝ} {c : ℝ} (h0 : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ c * Q.et j) :
    Tendsto (fun j => f j * card (T.G j × B (T.L j)) / (Q.r j * card (T.G j × (Q.P j × Bool)))) T.U (𝓝 0) := by
  refine squeeze_zero (fun j => ?_) (fun j => ?_) (by simpa using Q.lim.const_mul (c / 2))
  · have := h0 j; have := Q.hr j; positivity
  · have a : (0 : ℝ) < card (Q.P j) := by exact_mod_cast Q.pos j
    have b : (0 : ℝ) < card (T.G j) := by exact_mod_cast Fintype.card_pos
    have := Q.hr j
    have e : c / 2 * (Q.et j * card (B (T.L j)) / (Q.r j * card (Q.P j))) =
        c * Q.et j * (card (T.G j) * card (B (T.L j))) / (Q.r j * (card (T.G j) * (card (Q.P j) * 2))) := by
      field_simp
    rw [e]
    simp only [card_prod, card_bool, Nat.cast_mul, Nat.cast_ofNat]
    gcongr
    exact h j

def Pre.scale : Scale where
  U := T.U
  le := T.le
  r := Q.r
  et := Q.et
  w j := card (T.G j × (Q.P j × Bool))
  r_ge := Q.hr
  et_ge := Q.het
  w_ge j := by
    have := Fintype.card_pos_iff.1 (Q.pos j)
    exact_mod_cast Fintype.card_pos
  small := by
    refine squeeze_zero (fun j => ?_) (fun j => ?_) (by simpa using Q.lim.const_mul (2 + Q.C))
    · have := Q.het j; have := Q.hr j
      have := log_nonneg' (card (T.G j × (Q.P j × Bool)))
      positivity
    · have a : (0 : ℝ) < card (Q.P j) := by exact_mod_cast Q.pos j
      have b : (0 : ℝ) < card (T.G j) := by exact_mod_cast Fintype.card_pos
      have c : (card (Q.P j) : ℝ) ≤ card (B (T.L j)) := by exact_mod_cast card_le_B (Q.places j)
      have hr := Q.hr j
      have he := Q.het j
      have hC := Q.hC
      have hl := Q.hlog j
      have h₁ : Real.log (2 * card (T.G j × (Q.P j × Bool)) + 2) ≤
          Real.log 2 + Real.log (2 * card (T.G j × B (T.L j)) + 2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        simp only [card_prod, card_bool, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith [mul_le_mul_of_nonneg_left c b.le]
      have h₂ : Q.et j / Q.r j ≤ Q.et j * card (B (T.L j)) / (Q.r j * card (Q.P j)) := by
        rw [← mul_div_mul_right _ _ a.ne']; gcongr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      rw [← mul_div_assoc]
      gcongr
      linarith [Real.log_two_lt_d9]

def Pre.sight : T.Sight where
  s := Q.scale
  U_eq := rfl
  P := Q.P
  σ := Q.σ
  places := Q.places
  w_eq _ := rfl
  adm := by
    refine (Q.to0 (f := fun j => Q.et j + Real.log (2 * card (T.G j × B (T.L j)) + 2)) (c := 1 + Q.C)
      (fun j => ?_) fun j => ?_).congr fun j => ?_
    · linarith [Q.het j, log_nonneg' (card (T.G j × B (T.L j)))]
    · linarith [Q.hlog j]
    · simp only [er, mu, Pre.scale]; congr 1; ring

variable {A : Arith}
def sc (t : ℝ) : ℝ≥0 := ⟨(√t)⁻¹, by positivity⟩
theorem sc_coe (t : ℝ) : (sc t : ℝ) = (√t)⁻¹ := rfl
theorem sc_sq {t : ℝ} (h : 0 < t) : (sc t : ℝ) ^ 2 * t = 1 := by
  rw [sc_coe, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
theorem sc_sqrt {t : ℝ} (h : 0 < t) (x : ℝ) : (sc t : ℝ) * √x = √(x / t) := by
  rw [sc_coe, Real.sqrt_div' _ h.le, div_eq_inv_mul]
theorem tendsto_sc {t : ℕ → ℝ} {l : Filter ℕ} (h : Tendsto t l atTop) : Tendsto (fun j => (sc (t j) : ℝ)) l (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
theorem par_sc {y : ℕ → A.M.F} {t : ℕ → ℝ} {C : ℝ} (ht : ∀ j, 0 < t j) (h : ∀ j, IsPar A (y j))
    (hn : ∀ j, nrm (y j) ^ 2 ≤ C * t j) : T.Par fun j => sc (t j) • y j := by
  refine ⟨√C, .of_forall fun j => ⟨?_, Real.le_sqrt_of_sq_le ?_⟩⟩
  · obtain ⟨c, x, hx, e⟩ := h j
    exact ⟨sc (t j) * c, x, hx, by beta_reduce; rw [e, mul_smul]⟩
  · rw [nrm_smul, mul_pow]
    have := mul_le_mul_of_nonneg_left (hn j) (sq_nonneg (sc (t j) : ℝ))
    rw [mul_left_comm, sc_sq (ht j), mul_one] at this
    exact this
theorem smul_boxSum (c : ℝ≥0) (x : ℕ → A.M.F) (J : ℕ) : boxSum (fun i => c • x i) J = c • boxSum x J := by
  induction J with
  | zero => simp [boxSum]
  | succ J ih => rw [boxSum, ih, boxSum, smul_box]
theorem mv_boxSum (g : GG Name) (x : ℕ → A.M.F) (J : ℕ) :
    boxSum (fun i => A.mv g (x i)) J = A.mv g (boxSum x J) := by
  induction J with
  | zero => exact (A.mv_zero g).symm
  | succ J ih => rw [boxSum, ih, boxSum, A.mv_box]
theorem nrm_mv (g : GG Name) (x : A.M.F) : nrm (A.mv g x) = nrm x := by
  rw [nrm, ← A.mv_zero g, (A.isometry_mv g).dist_eq, nrm]
theorem lift_conj {G Gen : Type} [Group G] (θ : G) (k k' : Gen → G) (h : ∀ x, θ * k x = k' x * θ) (w : FreeGroup Gen) :
    θ * FreeGroup.lift k w = FreeGroup.lift k' w * θ := by
  have : (MulAut.conj θ).toMonoidHom.comp (FreeGroup.lift k) = FreeGroup.lift k' := by
    ext x; simp [h]
  rw [← this]; simp
theorem log_near_one {z c : ℂ} {t : ℝ} (hc : ‖c‖ = 1) (ht : 1 ≤ t) (h : ‖z - c‖ ≤ Real.exp (-t)) :
    |Real.log ‖z‖| ≤ 1 := by
  have h₁ : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h₂ := Real.exp_neg_one_lt_d9
  have h₃ := abs_le.1 (abs_norm_sub_norm_le z c)
  have h₄ := Real.exp_one_gt_d9
  rw [abs_le, Real.le_log_iff_exp_le (by linarith), Real.log_le_iff_le_exp (by linarith)]
  constructor <;> linarith

end HeightLimitLattices.LC
