import Gln.GaussianModel.FiniteCovers.IsolatedValues.RepresentationMarks
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.CubeFace
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag Entropy Set Real MeasureTheory
open scoped BigOperators

variable {k : ReadingData} {n n' b : ℕ} {η η' Q Q' : ℝ}

theorem cap_le_bits (h : 0 < k.cap) : k.cap ≤ k.bits := le_div_self h.le (log_pos one_lt_two) (by linarith [log_two_lt_d9])

theorem tame_mono (h : k.Tame n) (l : n ≤ n') : k.Tame n' := fun i => Icc_subset_Icc (by gcongr; simp) (by gcongr; simp) (h i)

theorem full_mono (h : k.Full n η) (l : η ≤ η') : k.Full n η' := fun x c m y => (h x c m y).trans (by gcongr)

theorem long_mono (h : k.IsLong n Q) (p : 0 < k.cap) (q : 0 < Q') (l : Q' ≤ Q) : k.IsLong n Q' :=
  h.imp_right (.imp fun _ h => ⟨h.1, le_trans (by gcongr) h.2.1, full_mono h.2.2 (by gcongr)⟩)

variable {L : Lin} [World L]

theorem pair_bar_of_joint {x y : L.SubspaceFlag} (h : joint x y = x.law.prod y.law) (m : y.mean = 0) (s : ℝ) : pair y (bar b (s • x)) = 0 := by
  rw [Flag.pair_comm, bar, smul_def, Flag.comp_comp, pair_comp, h, integral_prod_mul (fun t => barFun b (max s 0 * t)) fun t => t]
  exact mul_eq_zero_of_right _ m

section
variable {C : Constants L} {G : Gauss C} {Ω α β : Type} [Fintype Ω] (M : Model G Ω) (v : Ω → α) (w : Ω → β) {s : ℝ} (h : ‖bar b (s • M.flag v)‖ ≤ 2)

theorem d2_flag_pair : d2 (M.flag fun x => (v x, w x)) (M.flag w) = √(given v w) := by
  have f : w.FactorsThrough fun x => (v x, w x) := fun _ _ => congrArg Prod.snd
  rw [d2_comm, M.d2_flag_of_factors f, given_of_factors f, given]

include h

theorem le_pair_neg : -(√(given v w) * 2) ≤ pair (M.neg w) (bar b (s • M.flag v)) := by
  have := (le_abs_self _).trans ((abs_pair_sub_le (M.neg fun x => (v x, w x)) (M.neg w) _).trans (mul_le_mul_of_nonneg_left h (d2_nonneg ..)))
  rw [pair_bar_of_joint (M.joint_flag_neg fun _ _ => congrArg Prod.fst) (by simp), M.d2_neg, d2_flag_pair] at this
  linarith

theorem le_pair_flag : pair (M.flag v) (bar b (s • M.flag v)) - √(given v w) * 2 ≤ pair (M.flag w) (bar b (s • M.flag v)) := by
  have a := (le_abs_self _).trans ((abs_pair_sub_le (M.flag fun x => (v x, w x)) (M.flag w) _).trans (mul_le_mul_of_nonneg_left h (d2_nonneg ..)))
  obtain ⟨y, -, -, -, law, free, sum, -⟩ := M.exists_part w v
  have c := le_pair_add_left y (M.flag v) (bar b (s • M.flag v))
  rw [sum, pair_bar_of_joint (y := y) (by rw [joint_swap, free, Measure.prod_swap]) (by simp [Flag.mean, law]),
    M.flag_congr (k := fun x => (w x, v x)) (k' := fun x => (v x, w x)) (by simp [and_comm])] at c
  rw [d2_flag_pair] at a
  linarith

end

variable [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P) (M : Model S.G (Box S.D n))

theorem norm_mark_sq (h : 0 < k.cap) (z) : ‖(S.mark M k k.bits).y z‖ ^ 2 = ent (k.var (S.form (S.round n z)) : Box S.D n → _) / k.bits := by
  simp only [Scene.mark]
  rw [Flag.norm_smul _ (by positivity), M.norm_flag, mul_pow, inv_pow, sq_sqrt (ent_nonneg _), sq_sqrt (h.le.trans (cap_le_bits h)), div_eq_inv_mul]

theorem norm_mark_le (h : 0 < k.cap) (z) : ‖(S.mark M k k.bits).y z‖ ≤ 1 :=
  (sq_le_one_iff₀ (by simp)).1 ((norm_mark_sq S M h z).trans_le (div_le_one_of_le₀ (k.ent_le _) (h.le.trans (cap_le_bits h))))

theorem d2_bar_mark (h : 0 < k.cap) (l : 100 ≤ b) (z) : d2 (bar b ((S.mark M k k.bits).y z)) ((S.mark M k k.bits).y z) ≤ 10⁻¹ :=
  ((IsNormal.smul ⟨_, M.law_flag _⟩ _).d2_bar_le (norm_mark_le S M h z) l).trans
    (inv_anti₀ (by norm_num) (by norm_cast; exact le_trans (by omega) (Nat.le_self_pow (by omega) b)))

theorem norm_bar_mark (h : 0 < k.cap) (l : 100 ≤ b) (z) : ‖bar b ((S.mark M k k.bits).y z)‖ ≤ 2 := by
  linarith [(abs_le.1 ((abs_norm_sub_le _ _).trans (d2_bar_mark S M h l z))).2, norm_mark_le S M h z]

omit [Linear Z] in
theorem on_compl_sites_of_on {ι : Type} [Finite ι] {X : L.Sub ι} (h : On S.G.sites X) : On P.sitesᶜ X :=
  let ⟨T, l, k⟩ := h; ⟨T, l.trans S.disjoint.subset_compl_right, k⟩

omit [Linear Z] in
theorem constW_q {Ω ι : Type} [Fintype Ω] [Fintype ι] {M : Model S.G Ω} {k : ι → Ω → ℤ} (F : Flags M k) (x) : (F.q x).In P.ConstW :=
  fun t => ⟨F.const x t, on_compl_sites_of_on S (F.onSites x t)⟩

abbrev average (c : Comb) (k : ReadingData) (t : c.Thresholds) (y : P.c.Point) : L.SubspaceFlag := (c.marking (fun _ => S.mark M k k.bits) t).avg y

abbrev weights (B : Blocks n) (D Λ : ℕ) (l : B.Index D) : ℝ := Λ ^ B.stage D l

def fall (c : Comb) (k : ReadingData) {B : Blocks n} {M' : Model S.G (B.State S.D)} (F : Flags M' (B.member S.D)) (Λ : ℕ) (T : Set (B.Index S.D))
    (y : P.c.Point) : ℝ :=
  𝔼 t, (pair (average S M c k t y) (F.q (weights B S.D Λ)) - pair (average S M c k t y) (F.q (weights B S.D Λ - T.indicator 1)))

def Slides (c : Comb) (k : ReadingData) (B : Blocks n) (r₁ r₂ : ℕ) (κ : ℝ) : Prop :=
  ∀ ⦃M' : Model S.G (B.State S.D)⦄ (F : Flags M' (B.member S.D)) ⦃Λ : ℕ⦄ (i : Fin S.D), M'.restrict .fst = M → 1 < Λ →
    ∀ᶠ y in P.c.generic, fall S M c k F Λ (B.hidden r₁ r₂ i) y ≤ √k.bits * κ

end FiniteCoverTheory.Isolation.Dither
