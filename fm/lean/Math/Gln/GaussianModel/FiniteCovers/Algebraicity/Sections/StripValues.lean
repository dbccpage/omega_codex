import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.StripJets
import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.LatticeCount
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}

variable (Q) in
def obey (v : ℕ × G) (m : GaussianFoundations.Flag (W.Sub Unit)) : W.Sub Unit := (GaussianFoundations.Flag.map (Q.curve v) left + GaussianFoundations.Flag.map m right) 0

variable (Q) in
def sections (S : Finset ℕ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : W.Sub Unit := S.inf fun q => Finset.univ.inf fun γ => Q.obey (q, γ) (C (q, γ))

variable (Q) in
def jets (S : Finset ℕ) (p p' : ℕ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (v : ℕ × G) : GaussianFoundations.Flag (W.Sub Unit) :=
  (GaussianFoundations.Flag.map (Q.base S p p' v) left + GaussianFoundations.Flag.map (C v) right)

theorem embL : GaussianFoundations.Flag.Map.IsEmb (left : GaussianFoundations.Flag.Map (W.Sub Unit) _) := Host.left_embed

theorem isEmb_right₂ : GaussianFoundations.Flag.Map.IsEmb (right : GaussianFoundations.Flag.Map (W.Sub Unit) _) := Host.isEmb_right.embed

theorem left_le_step {m : GaussianFoundations.Flag (W.Sub Unit)} (h : GaussianFoundations.Flag.const b ≤ m) (x : GaussianFoundations.Flag (W.Sub Unit)) (a : ℝ) :
    left (x a) ≤ (GaussianFoundations.Flag.map x left + GaussianFoundations.Flag.map m right) (a + b) := by
  refine le_trans ?_ (inf_apply_le_add_apply ..)
  rw [GaussianFoundations.Flag.map_apply, GaussianFoundations.Flag.map_apply, show m b = ⊤ from anchor_le_iff.1 h, GaussianFoundations.Flag.Map.top, inf_top_eq]

theorem le_sections : Y ≤ Q.sections S C ↔ ∀ v : ℕ × G, v.1 ∈ S → Y ≤ Q.obey v (C v) := by
  simp only [sections, Finset.le_inf_iff]
  exact ⟨fun h v m => h _ m _ (Finset.mem_univ _), fun h q m γ _ => h (q, γ) m⟩

theorem sections_mem (good : ∀ q ∈ S, Q.Good q) {D : CompleteSublattice (W.Sub Unit)} (l : ∀ X, extendedHeight X = 0 → left X ∈ D)
    (r : ∀ v t, right ((C v) t) ∈ D) : Q.sections S C ∈ D := by
  have h (v : ℕ × G) (m : v.1 ∈ S) : Q.obey v (C v) ∈ D := step_add_mem_cone₂
    (fun t => by rw [GaussianFoundations.Flag.map_apply]; exact l _ (neutral_iff.1 (Q.neutral_curve (good _ m)) t))
    (fun t => by rw [GaussianFoundations.Flag.map_apply]; exact r v t) 0
  exact finset_inf_mem fun q m => finset_inf_mem fun γ _ => h (q, γ) m

theorem Small.mem_neutrals (h : Q.Small S C) (v t) : right ((C v) t) ∈ neutralSublattice W :=
  NeutralBundleDegrees.mem_neutrals.2 ((ht_emb Host.isEmb_right _).trans (neutral_iff.1 (h.neutral v) t))

theorem left_mem_neutrals (X) (h : extendedHeight X = 0) : left X ∈ neutralSublattice W :=
  mem_neutrals.2 ((ht_left _).trans h)

theorem Small.ht_sections (h : Q.Small S C) : extendedHeight (Q.sections S C) = 0 :=
  NeutralBundleDegrees.mem_neutrals.1 (sections_mem h.good left_mem_neutrals h.mem_neutrals)

theorem Small.le_len_sections (h : Q.Small S C) : 1 + GaussianFoundations.Flag.mean (av C) ≤ GaussianFoundations.rk (Q.sections S C) := by
  obtain ⟨b, b0, le, cap⟩ := h.range
  suffices GaussianFoundations.exc ⊤ (Q.sections S C) ≤ -GaussianFoundations.Flag.mean (av C) by rw [GaussianFoundations.excess_of_ge₂ le_top, len_whole, total_eq] at this; linarith
  rw [mean_av h.isMarking, ← mass_neg, mass_eq_sum (h.map (-GaussianFoundations.Flag.mean ·)).zero]
  refine (Shtuka₂.Scaling.gap_le_sum ..).trans (Finset.sum_le_sum fun q m => ?_)
  have cap (v) : C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := FiniteCoverTheory.Flags.InCap.mono (cap v) (by nlinarith [Nat.one_le_cast (α := ℝ).2 (Finset.card_pos.2 ⟨q, m⟩)]) le_rfl
  by_cases split : K.Split q
  · rw [Finset.sum_div]
    refine (Shtuka₂.Scaling.gap_le_sum ..).trans (Finset.sum_le_sum fun γ _ => ?_)
    rw [div_eq_inv_mul]
    exact corank_le (indep (isProd (W := W))) (cap _) (fun a x y => div_eq_inv_mul a _ ▸ Q.len_curve split x y) (by positivity)
  · simp only [obey, fun γ => h.unsplit q γ 1 split, Q.curve_eq_ord_of_not_split (v := (q, _)) split]
    rw [Finset.inf_const Finset.univ_nonempty]
    simpa [neg_div] using corank_le (indep (isProd (W := W))) (cap (q, 1)) (x := Q.ord q)
      (fun a x y => by rw [Q.len_ord (h.good q m) x y, one_mul]) zero_le_one

namespace Frame
variable (h : Q.Frame S p p' c) (k : Q.Small S C)
include h k

theorem isMarking_jets : IsMarking K.Split (Q.jets S p p' C) := h.marked.isMarking.prod k.isMarking Host.isProd

theorem translateAverage_jets (s : ℝ) (σ : G) : translateAverage (Q.jets S p p' C) s σ =
    (GaussianFoundations.Flag.map (translateAverage (Q.base S p p') s σ) left + GaussianFoundations.Flag.map (translateAverage C s σ) right) := by
  unfold translateAverage jets
  rw [turn_prod Host.isProd, averageProd Host.isProd (h.marked.isMarking.turn s σ) (k.isMarking.turn s σ), flag_smul_add,
    GaussianFoundations.Flag.map_smul, GaussianFoundations.Flag.map_smul]

theorem left_le_jets {v : ℕ × G} (n : v.1 ∉ S) (a : ℝ) : left ((Q.base S p p' v) a) ≤ (Q.jets S p p' C v) a := by
  simpa only [add_zero, jets] using left_le_step (b := 0) (m := C v) (by simp [k.zero v n]) _ a

theorem sections_le (v : ℕ × G) : Q.sections S C ≤ (Q.jets S p p' C v) 0 := by
  by_cases m : v.1 ∈ S
  · simpa only [jets, base, m, ite_true, obey] using le_sections.1 (le_refl (Q.sections S C)) v m
  · refine le_trans ?_ (h.left_le_jets k m 0)
    rw [step_eq_top (h.inCap_base v) le_rfl, GaussianFoundations.Flag.Map.top left]
    exact le_top

theorem le_loc_sub (hs : 0 < s) (σ : G) (le : X ≤ Y) (sub : Y ≤ Q.sections S C ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a) :
    s * (a + a') * (GaussianFoundations.rk Y - GaussianFoundations.rk X) ≤ loc (turn (Q.jets S p p' C) s σ) (GaussianFoundations.Flag.ind Y) - loc (turn (Q.jets S p p' C) s σ) (GaussianFoundations.Flag.ind X) := by
  have m := (h.isMarking_jets k).turn s σ
  simp only [le_inf_iff] at sub
  have := mass_le_mass (isMarking_over K.Split {p, p'} fun q => s * (if q = p then a else a') * (GaussianFoundations.rk Y - GaussianFoundations.rk X)).toSupp
    ((m.supp_J (GaussianFoundations.Flag.ind Y)).map₂ (m.supp_J (GaussianFoundations.Flag.ind X)) fun _ x y => x - y) fun ⟨q, γ⟩ => by
      have e (t) (l : Y ≤ (Q.jets S p p' C (q, γ * σ⁻¹)) t) := le_J_sub (q, γ) (m := turn (Q.jets S p p' C) s σ (q, γ))
        (a := s * t) le (by rwa [turn, GaussianFoundations.Flag.smul_apply _ hs, mul_div_cancel_left₀ _ hs.ne'])
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs with x y
      · subst y
        exact e _ (sub.2.trans (by simpa only [h.base_fst] using h.left_le_jets k (v := (q, γ * σ⁻¹)) h.fst_notMem a))
      · obtain rfl := x.resolve_left y
        exact e _ (sub.1.2.trans (by simpa only [h.base_snd] using h.left_le_jets k (v := (q, γ * σ⁻¹)) h.snd_notMem a'))
      · simpa using e 0 (sub.1.1.trans (h.sections_le k _))
  rw [mass_sub (m.supp_J _) (m.supp_J _), mass_over _ fun q => s * (if q = p then a else a') * (GaussianFoundations.rk Y - GaussianFoundations.rk X),
    Finset.sum_pair h.ne] at this
  simp only [ite_true, h.ne.symm, ite_false] at this
  exact le_trans (by linarith) this

theorem le_step_jets (hs : 0 < s) (σ : G) (a a' : ℝ) :
    Q.sections S C ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a ≤ (translateAverage (Q.jets S p p' C) s σ) (a + a') := by
  have n := ht_inf_zero (ht_inf_zero k.ht_sections (eht_horizontalVanishing h.snd a')) (eht_horizontalVanishing h.fst a)
  rw [translateAverage, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 hs), div_inv_eq_mul, mul_comm _ s]
  refine le_av_apply ((h.isMarking_jets k).turn s σ) (ht_ne_of_zero n) fun X le _ => ?_
  rw [dg_eq_loc_sub_eht, dg_eq_loc_sub_eht, n, ENNReal.toReal_zero]
  linarith [h.le_loc_sub k hs σ le le_rfl, (extendedHeight X).toReal_nonneg]

theorem gap_le (t : Thin B) {V : GaussianFoundations.Flag (W.Sub Unit)} (cap : V ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1))
    (le : ∀ a > 0, V a ≤ (translateAverage (Q.jets S p p' C) (exp B.lo) B.σ) a) :
    GaussianFoundations.Flag.excess V (GaussianFoundations.Flag.ind (Q.stripVanishing B) ⊔ GaussianFoundations.Flag.map (lam C B) right) 0 ≤ B.mass * Q.slack c B := by
  obtain ⟨i, e⟩ := above_sub (X := Q.stripVanishing B) (y := GaussianFoundations.Flag.map (lam C B) right)
    (z := GaussianFoundations.Flag.shift (translateAverage (Q.jets S p p' C) (exp B.lo) B.σ) B.mass) fun a => by
      rw [GaussianFoundations.Flag.map_apply, lam, GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.shift_apply, h.translateAverage_jets k]
      simpa only [sub_add_sub_cancel'] using h.right_le t (exp_pos B.lo) B.σ (translateAverage C (exp B.lo) B.σ) (a - 1)
  rw [gap_eq_integral]
  refine (integral_mono (integrable_gap ..) i fun a => ?_).trans (e.ge.trans ?_)
  · simp only [GaussianFoundations.Flag.sup_apply, GaussianFoundations.Flag.ind_apply]
    split_ifs with x y
    · exact (FiniteCoverTheory.Flags.exc_eq_zero_of_le (by simp)).trans_le (GaussianFoundations.exc_nonneg ..)
    · exact FiniteCoverTheory.Flags.excess_mono_left ((le a (not_le.1 x)).trans (GaussianFoundations.Flag.le_def.1 (GaussianFoundations.Flag.le_shift _ t.mass_pos.le) a)) _
    · exact (FiniteCoverTheory.Flags.exc_eq_zero_of_le ((step_eq_bot cap (not_le.1 y)).trans_le bot_le)).trans_le (GaussianFoundations.exc_nonneg ..)
  · have f (x y) := pair_cylinder_expansion Host.isProd (le_refl (Q.ker B)) ⊥ x y
    simp only [GaussianFoundations.Flag.Map.bot, inf_bot_eq, sup_bot_eq, GaussianFoundations.rk_bot] at f
    have g := f 0 (lam C B)
    rw [GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.flag_zero_add, GaussianFoundations.Flag.pair_zero_right] at g
    have b := h.above_base t
    rw [above_shift, h.translateAverage_jets k, t.rk_stripVanishing]
    simp only [above, f, g, GaussianFoundations.Flag.mean_add, embL.mean, isEmb_right₂.mean, t.len_ker] at b ⊢
    simp only [lam, GaussianFoundations.Flag.mean_shift, rate_one]
    linarith

theorem degree_sub_le_modulo_cylinder (t : Thin B) (a : ℝ) (le : Q.stripVanishing B ⊔ right ((lam C B) a) ≤ Y) (fin : extendedHeight Y ≠ ∞) :
    dg (turn (Q.jets S p p' C) (exp B.lo) B.σ) Y -
      dg (turn (Q.jets S p p' C) (exp B.lo) B.σ) (Q.stripVanishing B ⊔ right ((lam C B) a)) ≤
    exp B.lo * (a * (GaussianFoundations.rk Y - GaussianFoundations.rk (Q.stripVanishing B ⊔ right ((lam C B) a))) + B.mass * Q.slack c B) := by
  have pr := Host.isProd (W := W)
  have pos := exp_pos B.lo
  have m := k.isMarking.turn (exp B.lo) B.σ
  have k₁ := above_average_le_degree_sub ((h.isMarking_jets k).turn (exp B.lo) B.σ) fin
  rw [← dil_translateAverage _ pos, above_dil _ _ pos.le] at k₁
  have k₂ := above_mono (X := Y) (y := GaussianFoundations.Flag.map (lam C B) right)
    (z := GaussianFoundations.Flag.shift (translateAverage (Q.jets S p p' C) (exp B.lo) B.σ) B.mass) fun a => by
      rw [GaussianFoundations.Flag.map_apply, lam, GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.shift_apply, h.translateAverage_jets k]
      refine le_trans ?_ (sup_le_sup_right (le_sup_left.trans le) _)
      simpa only [sub_add_sub_cancel'] using h.right_le t pos B.σ (translateAverage C (exp B.lo) B.σ) (a - 1)
  have k₃ := pair_sub_le (y := GaussianFoundations.Flag.map (lam C B) right) (a := a) (by rw [GaussianFoundations.Flag.map_apply]; exact le_sup_right) le
  obtain ⟨fz, ez⟩ : extendedHeight ((lam C B) a) ≠ ∞ ∧ dg (turn C (exp B.lo) B.σ) ((lam C B) a) =
      GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind ((lam C B) a)) (av (turn C (exp B.lo) B.σ)) := by
    rw [lam, GaussianFoundations.Flag.shift_apply, translateAverage, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 pos)]; exact deg_step _ m
  have k₄ := len_le_len (le_sup_left.trans le)
  generalize (lam C B) a = Z at *
  have c₁ := degree_cylinder_eq pr (h.marked.isMarking.turn (exp B.lo) B.σ) m (le_top (a := Q.ker B)) t.ht_ker (by simp) fz
  have c₂ := degree_cylinder_eq pr (h.marked.isMarking.turn (exp B.lo) B.σ) m (le_refl ⊤) (by simp) (by simp) fz
  have c₃ := pair_cylinder_expansion pr (le_top (a := Q.ker B)) Z 0 (lam C B)
  have top := (degree_top_eq_mass_mean (turn C (exp B.lo) B.σ)).trans (mean_av m).symm
  rw [← dil_translateAverage _ pos] at ez top
  rw [← turn_prod pr] at c₁ c₂
  simp only [GaussianFoundations.Flag.Map.top, top_inf_eq, top_sup_eq, ez, top, GaussianFoundations.Flag.mean_smul _ pos.le, GaussianFoundations.Flag.pair_smul_right _ _ pos.le, t.len_ker, len_whole, total_eq,
    GaussianFoundations.Flag.map_zero, FiniteCoverTheory.Flags.flag_zero_add, GaussianFoundations.Flag.pair_zero_right] at c₁ c₂ c₃
  rw [above_shift, above, isEmb_right₂.mean] at k₂
  rw [c₃] at k₃
  rw [t.rk_stripVanishing] at k₄
  have l₁ : GaussianFoundations.Flag.mean (lam C B) = GaussianFoundations.Flag.mean (translateAverage C (exp B.lo) B.σ) + 1 := by rw [lam, GaussianFoundations.Flag.mean_shift, rate_one, mul_one]
  have l₂ : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Z) (lam C B) = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Z) (translateAverage C (exp B.lo) B.σ) + GaussianFoundations.rk Z := by simp [lam, GaussianFoundations.Flag.pair_shift_right]
  rw [l₁] at k₂
  rw [l₁, l₂] at k₃
  have big : B.mass ≤ Q.slack c B := by
    have := t.slack_nonneg (Q := Q) le_rfl
    simp only [slack] at this ⊢
    nlinarith [t.mass_le, t.pos, h.one_le]
  unfold jets at *
  linarith [mul_le_mul_of_nonneg_left (h.degree_strip_jets_le t) (sub_nonneg.2 (len_le_one Z)), mul_le_mul_of_nonneg_left k₂ pos.le,
    mul_le_mul_of_nonneg_left k₃ pos.le, mul_le_mul_of_nonneg_left k₄ (mul_pos pos t.mass_pos).le,
    mul_le_mul_of_nonneg_left big (mul_nonneg (mul_pos pos t.mass_pos).le (GaussianFoundations.rk_nonneg Z))]

theorem mul_gap_le (t : Thin B) {d : ℝ} (b : ℝ) (fin : extendedHeight Y ≠ ∞) (sub : Y ≤ Q.sections S C ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a)
    (lies : Lies 𝒟 (insert p (insert p' S)) Y (Q.stripVanishing B) (d * exp B.lo)) :
    (a + a' + d - b) * GaussianFoundations.exc Y (Q.stripVanishing B ⊔ right ((lam C B) b)) ≤
      (extendedHeight Y).toReal / exp B.lo + B.mass * Q.slack c B := by
  have pos := exp_pos B.lo
  have fx : extendedHeight (Q.stripVanishing B ⊔ right ((lam C B) b)) ≠ ∞ := ht_sup_ne t.eht_stripVanishing_ne_top <| by
    rw [ht_emb Host.isEmb_right, lam, GaussianFoundations.Flag.shift_apply, translateAverage, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 pos)]
    exact (deg_step _ (k.isMarking.turn _ _)).1
  have up := h.degree_sub_le_modulo_cylinder k t b (le_sup_left (b := Y)) (ht_sup_ne fx fin)
  have l := deg_lies (S := insert p (insert p' S)) ((h.isMarking_jets k).turn (exp B.lo) B.σ) (fun v n => by
    rw [turn, jets, h.marked.zero (v.1, v.2 * B.σ⁻¹) n, k.zero (v.1, v.2 * B.σ⁻¹) fun m => n (by simp [show v.1 ∈ S from m])]
    simp)
    fx fin (lies.mono le_rfl le_sup_left)
  generalize Q.stripVanishing B ⊔ _ = X at *
  have low := h.le_loc_sub k pos B.σ (inf_le_right (a := X)) sub
  rw [show GaussianFoundations.rk Y - GaussianFoundations.rk (X ⊓ Y) = GaussianFoundations.exc Y X by rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm]] at low
  rw [show GaussianFoundations.rk (X ⊔ Y) - GaussianFoundations.rk X = GaussianFoundations.exc Y X by rw [FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, sup_comm]] at up
  simp only [dg, deg, height_indic] at l up
  rw [div_add' _ _ _ pos.ne', le_div_iff₀ pos]
  linarith [(extendedHeight (X ⊓ Y)).toReal_nonneg]

end Frame
end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
