import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.HomotopyOperators

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Topology MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} {x : Point n}

lemma norm_le_len (p : Fin n → ℂ) (i) : ‖p i‖ ≤ len p :=
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖p i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i))

lemma norm_mul_ell (p : Fin n → ℂ) (i a j) : ‖p i * ell p a j‖ ≤ 2 := by
  have u (i) : ‖(len p : ℂ)⁻¹ * p i‖ ≤ 1 := by
    have l : 0 ≤ len p := Real.sqrt_nonneg _
    simpa [abs_of_nonneg l] using inv_mul_le_one_of_le₀ (norm_le_len p i) l
  rw [show p i * ell p a j = (len p : ℂ)⁻¹ * p i * ((if a = j then 1 else 0) - (len p : ℂ)⁻¹ * p a * conj ((len p : ℂ)⁻¹ * p j)) by
    simp only [ell, map_mul, map_inv₀, Complex.conj_ofReal]; ring]
  exact (norm_mul_le_of_le (u i) (norm_sub_le_of_le (r₁ := 1) (by split_ifs <;> simp)
    (norm_mul_le_of_le (u a) ((Complex.norm_conj _).trans_le (u j))))).trans (by norm_num)

lemma norm_mul_proj (p : Fin n → ℂ) (v : Flat n) (f : Fin n → Period n) (i j) :
    ‖p i * proj p (fun a => v (f a)) j‖ ≤ 2 * n * ‖v‖ := by
  simp only [proj, mul_sum, mul_left_comm (p i)]
  refine (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (norm_le_pi_norm v (f a)) (norm_mul_ell p i a j)).trans ?_
  simp; linarith

def rho (x : Point n) : ℝ := ‖fun a : Fin n × Fin n => x.2.1 a.1 * βC a.2 x‖

lemma rho_shift (v : Flat n) (hx : x ∈ dom n) : rho x ≤ rho (shift v x) + 2 * n * ‖v‖ * (1 + ‖yAt x‖) := by
  refine (norm_le_insert' _ _).trans (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_))
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_sub_le_of_le (norm_mul_le_of_le (le_refl ‖yAt x‖)
    (norm_mul_proj x.2.1 v .inl a.1 a.2)) (norm_mul_proj x.2.1 v .inr a.1 a.2)).trans (by linarith))
  simp only [Pi.sub_apply, βC_shift v hx, shift_p]; ring

def within (n : ℕ) (r : ℝ) : Submodule ℂ (Forms n) where
  carrier := {W | ∀ x ∈ dom n, r * (1 + ‖yAt x‖) < rho x → W x = 0}
  zero_mem' _ _ _ := rfl
  add_mem' a b x hx h := by simp [a x hx h, b x hx h]
  smul_mem' c _ a x hx h := by simp [a x hx h]

lemma within_mono {r s : ℝ} (h : r ≤ s) : within n r ≤ within n s := fun _ w x hx l => w x hx (lt_of_le_of_lt (by gcongr) l)

theorem diffOps_within {B : FormOperator n} (b : B ∈ diffOps n) {r} : ∀ W ∈ within n r, B W ∈ within n r := by
  induction b using Algebra.adjoin_induction with
  | algebraMap c => exact fun _ => Submodule.smul_mem _ c
  | add A B _ _ a b => exact fun W w => add_mem (a W w) (b W w)
  | mul A B _ _ a b => exact fun W w => a _ (b W w)
  | mem B b =>
    intro W w x hx h
    obtain ⟨c, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := b
    · simp [w x hx h]
    · simp [w x hx h]
    have y : ContinuousAt yAt x := ((yC.smooth.congr fun _ _ => (yC_apply_eq_yAt _).symm) x hx).continuousAt
    have c : ContinuousAt rho x := (continuousAt_pi.2 fun a : Fin n × Fin n => ((pC a.1 * βC a.2).smooth x hx).continuousAt).norm
    rw [wd_apply hx, wirtingerDeriv_congr (G := fun _ => 0), wirtingerDeriv_const]
    filter_upwards [isOpen_dom.mem_nhds hx, ContinuousAt.eventually_lt (f := fun x => r * (1 + ‖yAt x‖)) (by fun_prop) c h] using w

theorem mild_within {T : ℝ → FormOperator n} (t : T ∈ mild n) : ∃ C : ℝ, ∀ R r, ∀ W ∈ within n r, T R W ∈ within n (r + C * |R|) := by
  induction t using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨0, fun R r W w => by simpa using Submodule.smul_mem _ c w⟩
  | add A B _ _ a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
    exact ⟨max C D, fun R r W w => add_mem (within_mono (by gcongr; simp) (a R r W w)) (within_mono (by gcongr; simp) (b R r W w))⟩
  | mul A B _ _ a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
    exact ⟨D + C, fun R r W w => within_mono (by linarith) (a R _ _ (b R r W w))⟩
  | mem T t =>
    cases t with
    | op b => exact ⟨0, fun R r W w => by simpa using diffOps_within (ops_le b) W w⟩
    | radius => exact ⟨0, fun R r W w => by simpa using Submodule.smul_mem _ (R : ℂ) w⟩
    | conv k =>
      obtain ⟨s, b⟩ := k.bounded
      refine ⟨2 * n * s, fun R r W w x hx h => (conv_apply k R W hx).trans (integral_eq_zero_of_ae (.of_forall fun a => ?_))⟩
      by_cases z : k.φ a = 0
      · simp [z]
      refine smul_eq_zero_of_right _ (w _ ((shift_mem _ x).2 hx) ?_)
      have l := rho_shift (R • k.pos a) hx
      grw [norm_smul, b a z, Real.norm_eq_abs] at l
      rw [yAt_shift _ hx]; linarith

theorem made_within {B : FormOperator n} (b : B ∈ made n) {W r} (w : W ∈ within n r) : ∃ s, B W ∈ within n s := by
  have e {W : Forms n} : W ∈ ⨆ r, within n r ↔ ∃ r, W ∈ within n r :=
    Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ => within_mono)
  have k {T : ℝ → FormOperator n} (t : T ∈ mild n) (R) : ∀ W ∈ ⨆ r, within n r, T R W ∈ ⨆ r, within n r := fun W w =>
    let ⟨r, w⟩ := e.1 w; let ⟨_, c⟩ := mild_within t; e.2 ⟨_, c R r W w⟩
  exact e.1 (made_keeps (k (IsMild.op (mul_mem d₁_mem d₂_mem)).mem 0) (k K₀_mild)
    (fun R => by simpa using k (sub_mem (one_mem _) step_mild) R) b W (e.2 ⟨r, w⟩))

end FormsAsCovers.Infinity.Newton
