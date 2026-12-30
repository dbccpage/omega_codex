import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.VanishingSeriesShort
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady
open Finset Matrix Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm
open Newton hiding mul move
open Polar (move Within)
open scoped ContDiff ComplexConjugate
variable {n m : ℕ} {h : Matrix (Fin n) (Fin n) ℂ} {f : Point n → ℂ} {x y : Point n} {R : ℝ}

def turnBlock (h : Matrix (Fin n) (Fin n) ℂ) : Period n → Period n → ℂ
  | .inl i, .inl j => h i j
  | .inr k, .inr j => if k = j then 1 else 0
  | _, _ => 0

def translationPullbackMatrix (h : Matrix (Fin n) (Fin n) ℂ) : Idx n → Idx n → ℂ
  | .inl b, .inl a => turnBlock h b a
  | .inr b, .inr a => conj (turnBlock h b a)
  | _, _ => 0

theorem smooth_move (h : Matrix (Fin n) (Fin n) ℂ) : ContDiff ℝ ∞ (move h 1) := ((Polar.moveContinuousLinearMap₂ h 1).restrictScalars ℝ).contDiff

def turn (h : Matrix (Fin n) (Fin n) ℂ) (k : Fn n) : Fn n :=
  ⟨fun x => k.1 (move h 1 x), k.2.1.comp (smooth_move h), fun c d e x => by simp only [Polar.move_rescale, k.2.2 c d e]⟩

theorem der_turn (s : ContDiff ℝ ∞ f) (t a) : der t a (fun x => f (move h 1 x)) = fun x => ∑ b, translationPullbackMatrix h b a * der t b f (move h 1 x) := by
  ext x
  obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by rcases a with a | a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
  trans ∑ b, tw e (turnBlock h b a) * der t (idx e b) f (move h 1 x)
  · rw [sum_tw_mul_der_eq_wirtinger, der, show (idx e a).isRight = e by cases e <;> rfl]
    refine wirtinger_eq_of_eq_on_line (diff (s.comp (smooth_move h))) (diff s) (fun r => ?_) e
    show f (Polar.moveContinuousLinearMap₂ h 1 _) = _
    rw [map_add, map_smul]
    congr 3
    show move h 1 _ = _
    rcases t <;> rcases e <;> rcases a with a | a <;> ext <;>
      simp [move, Norm.vec, idx, dir, slide, du, turnBlock, Norm.sign, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, sum_mul]
  · rw [Fintype.sum_sum_type (α₁ := Period n)]
    rcases e <;> simp [idx, translationPullbackMatrix, -Fintype.sum_sum_type]

theorem hessM_comp_move (s : ContDiff ℝ ∞ f) : hessianMatrix (fun x => f (move h 1 x)) x = fun a b => ∑ p, ∑ q, translationPullbackMatrix h p a * translationPullbackMatrix h q b * hessianMatrix f (move h 1 x) p q := by
  have r (a b) : der false a (der true b fun x => f (move h 1 x)) x = ∑ q, ∑ p, translationPullbackMatrix h p a * translationPullbackMatrix h q b * der false p (der true q f) (move h 1 x) := by
    have k (q) : ContDiff ℝ ∞ fun x => der true q f (move h 1 x) := (contDiff_der s true q).comp (smooth_move h)
    rw [der_turn s, der, wirtingerDeriv_sum fun q _ => diff (contDiff_const.mul (k q))]
    refine sum_congr rfl fun q _ => (congrFun (der_const_mul (k q) _ false a) x).trans ?_
    rw [der_turn (contDiff_der s true q), mul_sum]
    exact sum_congr rfl fun p _ => by ring
  ext a b
  simp only [hessianMatrix, curl, r, mul_sub, sum_sub_distrib, mul_comm (translationPullbackMatrix h _ b)]
  rw [sum_comm]

theorem hessProd_turn (k : Fin m → Fn n) : subst (translationPullbackMatrix h) (hessProd k (move h 1 x)) = hessProd (turn h <| k ·) x := by
  induction m with
  | zero => exact subst_exteriorUnit _
  | succ m ih => rw [hessProd_succ, hessProd_succ, subst_by₂, ih, ← hessM_comp_move (Norm.smooth _)]; rfl

theorem subst_one (w : ExteriorFockSpace (Idx n)) : subst (translationPullbackMatrix 1) w = w := by
  rw [show translationPullbackMatrix (n := n) 1 = fun a => Pi.single a 1 by ext ((a | a) | a | a) ((b | b) | b | b) <;> simp [translationPullbackMatrix, turnBlock, Pi.single_apply, one_apply, eq_comm], subst_diag]
  simp

theorem continuous_subst : Continuous fun q : Matrix (Fin n) (Fin n) ℂ × _ => subst (translationPullbackMatrix q.1) q.2 := by
  have entry a b : Continuous (translationPullbackMatrix (n := n) · a b) := by
    obtain (a | a) | a | a := a <;> obtain (b | b) | b | b := b <;> simp only [translationPullbackMatrix, turnBlock] <;>
      first | exact continuous_const | exact continuous_id.matrix_elem a b | exact (continuous_id.matrix_elem a b).star
  have one s : Continuous fun h => subst (translationPullbackMatrix (n := n) h) (Pi.single s 1) := by
    induction s using Finset.induction with
    | empty => simpa only [single_empty, subst_exteriorUnit] using continuous_const
    | insert a s m ih =>
      simp only [single_insert m, map_smul, subst_wedge, by₁_apply]
      exact (continuous_finsetSum _ fun b _ => (entry a b).smul ((wedge b).continuous.comp ih)).const_smul (_ : ℂ)
  refine (continuous_finsetSum univ fun s _ => ((continuous_apply s).comp continuous_snd).smul ((one s).comp continuous_fst)).congr fun q => ?_
  simp only [Function.comp, Pi.smul_apply', ← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]

variable (h) in
structure Slight : Prop where
  unit : IsUnit h.det
  le (v) : ‖v‖ ≤ 2 * ‖h *ᵥ v‖
  ge (v) : ‖h *ᵥ v‖ ≤ 2 * ‖v‖

theorem eventually_slight : ∀ᶠ h in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), Slight h := by
  have near i j := ((continuous_id.sub (continuous_const (y := (1 : Matrix (Fin n) (Fin n) ℂ)))).matrix_elem i j).norm.tendsto' 1 0 (by simp)
  filter_upwards [(continuous_id.matrix_det.tendsto' (1 : Matrix (Fin n) (Fin n) ℂ) 1 det_one).eventually_ne one_ne_zero,
    eventually_all.2 fun i => eventually_all.2 fun j => (near i j).eventually_le_const (show 0 < 1 / (2 * (n + 1) : ℝ) by positivity)] with h ne small
  have k v : ‖(h - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_dot (small i) (norm_le_pi_norm v)).trans (by
    nth_grw 1 [(lt_add_one (n : ℝ)).le]; apply le_of_eq; field_simp)
  simp only [sub_mulVec, one_mulVec] at k
  exact ⟨ne.isUnit, fun v => by linarith [k v, norm_le_insert (h *ᵥ v) v], fun v => by linarith [k v, norm_le_insert' (h *ᵥ v) v, norm_nonneg v]⟩

theorem Slight.within (s : Slight h) (w : Within R (move h 1 x)) : Within (2 * R) x := by
  have p := (norm_nonneg _).trans w.le
  obtain ⟨a, b, c⟩ := Polar.norm_point (move h 1 x)
  refine ⟨norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_,
    norm_prod_le_iff.2 ⟨(s.le _).trans (by gcongr; exact b.trans w.le), by simp only [move, vecMul_one] at c w; linarith [w.le]⟩⟩, fun v => ?_, ?_⟩
  · refine (norm_le_pi_norm (x.1 · j) i).trans ((s.le _).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg p).2 fun k => ?_) zero_le_two))
    exact le_of_eq_of_le (by simp only [move, mul_one]; rfl) ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ k).trans (a.trans w.le)))
  · grw [w.inv v, Infinity.Exact.move_fst, mul_one, ← mulVec_mulVec, s.ge]; linarith
  grw [w.dir, show ‖(move h 1 x).2.1‖ ≤ _ from s.ge x.2.1]; linarith

theorem tendsto_move (x : Point n) : Tendsto (fun q : Matrix (Fin n) (Fin n) ℂ × Point n => move q.1 1 q.2) (𝓝 (1, x)) (𝓝 x) := Continuous.tendsto'
  (((continuous_fst.matrix_mul (B := fun q : _ × Point n => .of q.2.1) continuous_snd.fst).matrix_mul continuous_const).prodMk (by fun_prop)) _ _ Polar.move_one

theorem translate_eq (γ) (x : Point n) : Norm.translate γ x = move 1 γ x := by simp only [move, one_mul, one_mulVec]; rfl

theorem same_move {Γ} : Same Γ x y → Same Γ (move h 1 x) (move h 1 y)
  | ⟨γ, i, c, d, e, eq⟩ => ⟨γ, i, c, d, e, by simp [← eq, translate_eq, Polar.move_rescale, Polar.move_move]⟩

theorem exists_same {Γ} (s : Same Γ (move h 1 x) y) : ∃ v, Same Γ x v ∧ move h 1 v = y := by
  obtain ⟨γ, i, c, d, e, rfl⟩ := s
  exact ⟨_, ⟨γ, i, c, d, e, rfl⟩, by simp [translate_eq, Polar.move_rescale, Polar.move_move]⟩

theorem move_mem {y₀} (unit : IsUnit h.det) (m : x ∈ Polar.domain n y₀) : move h 1 x ∈ Polar.domain n y₀ :=
  have g := True.Tubes.Generic.move (γ := 1) ⟨m.1, m.2.1, m.2.2.1⟩ unit (by simp)
  ⟨g.1, g.2.1, g.2.2, by rw [True.Tubes.y_move unit (by simp)]; exact m.2.2.2⟩

end FormsAsCovers.Summit.Exact.Steady
