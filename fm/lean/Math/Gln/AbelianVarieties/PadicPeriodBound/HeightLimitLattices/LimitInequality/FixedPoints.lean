import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitInequalityStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GroupAlgebraFourier

open Filter Topology Matrix Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.LC
open AbcFoundations HCone Tower Tower.Sight

theorem four0 (G : Type) [Group G] [Fintype G] : FourLaws 0 1 (fun _ => (1 : G)) :=
  fourierOperatorStatement_holds 0 1 _ (by simp) (fun _ _ _ => Subsingleton.elim _ _)

variable {A : Arith} {T : Tower} {W : LimitConeOverField A T} {S : T.Sight} (V : View W S)

theorem tame_translationMatrix (k : ∀ j, S.P j → T.G j) : Tame (S := S) fun j p => rightTranslationMatrix₂ ℂ (k j p) := by
  refine ⟨0, le_rfl, .of_forall fun j p => ?_⟩
  rw [zero_mul]
  refine ⟨(four0 _).prm_bd _, rightTranslationMatrix₂ ℂ (k j p)⁻¹, ?_, (four0 _).prm_bd _⟩
  rw [← ((four0 _).prm_mul ℂ _ _).1, inv_mul_cancel, ((four0 _).prm_mul ℂ 1 1).2]

theorem act_translationMatrix_reduction (k : ∀ j, T.G j) (hk : Tower.Inv fun j => rightTranslationMatrix₂ (T.L j) (k j)) (x : W.X) :
    V.act (fun j _ => rightTranslationMatrix₂ ℂ (k j)) (V.red x) = V.red (W.op (fun j => rightTranslationMatrix₂ (T.L j) (k j)) x) := by
  refine V.off_red _ _ (tame_translationMatrix _) hk ⟨0, le_rfl, fun ε hε => .of_forall fun j p => ⟨0, ?_, fun v _ => ?_⟩⟩ x
  · simp only [Matrix.rank_zero, Nat.cast_zero]; positivity
  · have : rightTranslationMatrix₂ ℂ (k j) - (rightTranslationMatrix₂ (T.L j) (k j)).map (S.σ j p) = 0 := by
      ext a b; simp [rightTranslationMatrix₂, apply_ite (S.σ j p)]
    simp only [this, zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    positivity

theorem card_pos (j) : (0 : ℝ) < card (S.P j) := by
  have h := S.s.w_ge j
  rw [S.w_eq] at h
  rcases Nat.eq_zero_or_pos (card (S.P j)) with h0 | h0
  · simp [card_prod, h0] at h; linarith
  · exact_mod_cast h0

theorem mean_le {f : ∀ j, S.P j → ℝ} {c d : ℝ} {g : ℕ → ℝ} (h : S.Mean f c) (hg : Tendsto g T.U (𝓝 d))
    (hf : ∀ j p, f j p ≤ g j) : c ≤ d := by
  refine le_of_tendsto_of_tendsto' h hg fun j => ?_
  rw [div_le_iff₀ (card_pos j)]
  refine (Finset.sum_le_sum fun p _ => hf j p).trans ?_
  simp [mul_comm]
theorem mean_ge {f : ∀ j, S.P j → ℝ} {c d : ℝ} {g : ℕ → ℝ} (h : S.Mean f c) (hg : Tendsto g T.U (𝓝 d))
    (hf : ∀ j p, g j ≤ f j p) : d ≤ c := by
  refine le_of_tendsto_of_tendsto' hg h fun j => ?_
  rw [le_div_iff₀ (card_pos j)]
  refine le_trans ?_ (Finset.sum_le_sum fun p _ => hf j p)
  simp [mul_comm]

theorem dist_fam_le {y z : S.Fam A} (hy : V.Low y) (hz : V.Low z) {d : ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g T.U (𝓝 d)) (h : ∀ j p, dist (y j p) (z j p) ≤ g j) : dist (V.fam y) (V.fam z) ≤ d := by
  have h0 : 0 ≤ d := ge_of_tendsto' hg fun j => by
    obtain ⟨p⟩ : Nonempty (S.P j) := Fintype.card_pos_iff.1 (by exact_mod_cast card_pos j)
    exact dist_nonneg.trans (h j p)
  exact (abs_le_of_sq_le_sq' (mean_le (V.low_dist y z hy hz) (hg.pow 2) fun j p =>
    pow_le_pow_left₀ dist_nonneg (h j p) 2) h0).2
theorem le_dist_fam {y z : S.Fam A} (hy : V.Low y) (hz : V.Low z) {d : ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g T.U (𝓝 d)) (h : ∀ j p, g j ≤ dist (y j p) (z j p)) : d ≤ dist (V.fam y) (V.fam z) := by
  have := mean_ge (V.low_dist y z hy hz) ((hg.max (tendsto_const_nhds (x := 0))).pow 2) fun j p =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le (h j p) dist_nonneg) 2
  exact (le_max_left _ _).trans (abs_le_of_sq_le_sq' this dist_nonneg).2

theorem low_zero {y : S.Fam A} (hy : V.Low y) : V.Low (fun _ _ => 0) ∧ V.fam (fun _ _ => 0) = 0 := by
  simpa using V.low_smul 0 y hy
theorem mean_nrm {y : S.Fam A} (hy : V.Low y) : S.Mean (fun j p => nrm (y j p) ^ 2) (nrm (V.fam y) ^ 2) := by
  have := V.low_dist y _ hy (low_zero V hy).1
  rwa [(low_zero V hy).2] at this
theorem nrm_fam_le {y : S.Fam A} (hy : V.Low y) {d : ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g T.U (𝓝 d)) (h : ∀ j p, nrm (y j p) ≤ g j) : nrm (V.fam y) ≤ d := by
  have := dist_fam_le V hy (low_zero V hy).1 hg h
  rwa [(low_zero V hy).2] at this
theorem inner_family_eq_norm_sq {y z : S.Fam A} (hy : V.Low y) (hz : V.Low z) (h : ∀ j p, ip (y j p) (z j p) = nrm (z j p) ^ 2) :
    ip (V.fam y) (V.fam z) = nrm (V.fam z) ^ 2 := by
  have h₁ := (mean_nrm V hy).sub (mean_nrm V hz)
  have h₂ := V.low_dist y z hy hz
  have := tendsto_nhds_unique h₂ (h₁.congr fun j => by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by beta_reduce; rw [dist_sq_eq, h]; ring)
  rw [ip, this]; ring
theorem low_boxSum {y : ℕ → S.Fam A} (hy : ∀ i, V.Low (y i)) (J : ℕ) :
    V.Low (fun j p => boxSum (fun i => y i j p) J) ∧
      V.fam (fun j p => boxSum (fun i => y i j p) J) = boxSum (fun i => V.fam (y i)) J := by
  induction J with
  | zero => exact low_zero V (hy 0)
  | succ J ih =>
    have := V.low_box _ _ ih.1 (hy J)
    rw [ih.2] at this
    exact this
theorem low_const {y : ℕ → A.M.F} (hy : T.Par y) : V.Low fun j _ => y j :=
  V.low_par _ (hy.imp fun _ h => h.mono fun _ h _ => h)
theorem inner_le_inner_reduction₂ (x y : W.X) : ip x y ≤ ip (V.red x) (V.red y) := by
  have h := V.red_lip.dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h
  have := pow_le_pow_left₀ dist_nonneg h 2
  rw [ip, ip, V.red_nrm, V.red_nrm]; linarith
theorem act_zero {t : S.Mat} (h : Tame t) : V.act t 0 = 0 := by simpa using (V.act_iso t h).2 0 0

theorem fix_word {Gen : Type} (k : Gen → ∀ j, S.P j → T.G j) (z : V.Y)
    (h : ∀ x, V.act (fun j p => rightTranslationMatrix₂ ℂ (k x j p)) z = z) (w : FreeGroup Gen) :
    V.act (fun j p => rightTranslationMatrix₂ ℂ (FreeGroup.lift (fun x => k x j p) w)) z = z := by
  have mul : ∀ (a b : ∀ j, S.P j → T.G j) y, V.act (fun j p => rightTranslationMatrix₂ ℂ (a j p * b j p)) y =
      V.act (fun j p => rightTranslationMatrix₂ ℂ (a j p)) (V.act (fun j p => rightTranslationMatrix₂ ℂ (b j p)) y) := fun a b =>
    V.act_mul _ _ _ (tame_translationMatrix a) (tame_translationMatrix b) (.of_forall fun j p => ((four0 _).prm_mul ℂ _ _).1)
  have one : V.act (fun j p => rightTranslationMatrix₂ ℂ (1 : T.G j)) z = z := by
    have := mul (fun _ _ => 1) (fun _ _ => 1) z
    simp only [mul_one] at this
    exact ((V.act_iso _ (tame_translationMatrix fun _ _ => 1)).1.injective this).symm
  induction w using FreeGroup.induction_on with
  | one => simpa using one
  | of x => simpa using h x
  | inv_of x _ =>
    have := mul (fun j p => (k x j p)⁻¹) (k x) z
    simp only [inv_mul_cancel, one, h] at this
    simpa using this.symm
  | mul a b ha hb => simp only [map_mul]; rw [mul, hb, ha]

end HeightLimitLattices.LC
