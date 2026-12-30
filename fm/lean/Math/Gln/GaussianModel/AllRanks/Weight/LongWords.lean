import Gln.GaussianModel.AllRanks.Weight.Volume
import Gln.GaussianModel.AllRanks.Weight.LawOfLargeNumbers
import Gln.GaussianModel.AllRanks.Weight.ProbabilityMeasures

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Filter Topology

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G}

variable (F) in
structure Framed where
  {width : ℝ}
  seed : Seed F width
  word : Word F

namespace Framed

variable (l : Framed F)

def size : ℝ := l.width + l.word.deg

theorem size_pos : 0 < l.size := add_pos_of_pos_of_nonneg l.seed.width l.word.deg_nonneg

def index (X : Word F) : ℝ := l.seed.fat.vol (l.word.twist * X) / (l.seed.unit * l.size)

end Framed

variable (F) in
def long : Filter (Framed F × (C(F.Space, ℝ) → ℝ)) :=
  𝓟 {l | IsState l.2} ⊓ (comap (·.1.size) atTop ⊓ ⨅ X : Word F, comap (fun l => l.1.index X - l.2 X.exponent) (𝓝 0))

theorem long_state : ∀ᶠ l in long F, IsState l.2 := mem_inf_of_left (mem_principal_self _)

theorem long_size (r : ℝ) : ∀ᶠ l in long F, r ≤ l.1.size :=
  (tendsto_inf_right (tendsto_inf_left tendsto_comap)).eventually_ge_atTop r

theorem long_index (X : Word F) {ε : ℝ} (p : 0 < ε) : ∀ᶠ l in long F, |l.1.index X - l.2 X.exponent| ≤ ε :=
  (tendsto_inf_right (tendsto_inf_right (tendsto_iInf' X tendsto_comap))).abs.eventually_le_const (by simpa)

namespace Word

def Regular (Q : Word F) (w δ : ℝ) : Prop :=
  1 + Q.twist.lift (fun M => F.var.h1 M.B w / (1 - rk M.B)) (fun _ _ => by rw [Maass.Curve.Var.h1, Maass.Curve.Var.h1]; simp [smul_eq_perm]) ≤ δ * (w + Q.deg)

theorem eventually_regular (P M N : Word F) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ w : ℝ in atTop, ∀ m n : ℕ, m ≤ w → n ≤ w → (P * (M ^ m * N ^ n)).Regular w δ := by
  obtain ⟨a, b, e, s, h⟩ := exists_tails F.var
  let f w (Q : Word F) : ℝ × ℝ := Q.lift (fun M => (a w M.B, b w M.B)) fun g M => Prod.ext_iff.2 (e w g _ M.bdl)
  have mul {w} (l : 0 ≤ w) (P Q) : f w (P * Q) ≤ f w P + f w Q := by
    induction P, Q using ind₂ with | h M N o => rw [← word_mul o]; exact s w _ _ l M.bdl N.bdl M.ne_top N.ne_top (apart_iff_indep.1 (by apart))
  have pow {w : ℝ} {n : ℕ} (l : n ≤ w) (P Q) : f w (P * Q ^ n) ≤ f w P + w • f w Q := by
    have o := n.cast_nonneg.trans l
    refine le_trans ?_ (add_le_add_right (smul_le_smul_of_nonneg_right l (by induction Q with | h M => exact ((h _ M.bdl M.ne_top).2.2 w o).imp_right (·.1))) _)
    clear l
    induction n with
    | zero => simp
    | succ n k => grw [pow_succ, ← mul_assoc, mul o, k]; simp [add_smul, add_assoc]
  have t (Q) : Tendsto (fun w => w * (f w Q).1) atTop (𝓝 0) ∧ Tendsto (fun w => (f w Q).2) atTop (𝓝 0) := by
    induction Q with | h M => exact (h _ M.bdl M.ne_top).imp_right (·.1)
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have := i.add ((((i.mul (t P.twist).1).add (t M.twist).1).add (t N.twist).1).rexp.mul (((i.mul (t P.twist).2).add (t M.twist).2).add (t N.twist).2))
  filter_upwards [this.eventually_le_const (u := δ) (by simpa), eventually_gt_atTop 0] with w k o m n u u'
  have l := (pow u' _ N.twist).trans (add_le_add_left (pow u P.twist M.twist) _)
  rw [Regular, map_mul, map_mul, map_pow, map_pow, ← mul_assoc]
  generalize P.twist * M.twist ^ m * N.twist ^ n = Q at l
  induction Q with | h Q =>
  obtain ⟨-, n, q⟩ := (h _ Q.bdl Q.ne_top).2.2 w o.le
  refine le_trans ?_ (mul_le_mul k (le_add_of_nonneg_right (deg_nonneg _)) o.le p.le)
  refine (add_le_add_right (((div_le_iff₀' Q.pos).2 q).trans (mul_le_mul (Real.exp_le_exp.2 l.1) l.2 n (Real.exp_nonneg _))) _).trans_eq ?_
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inv_mul_cancel_left₀ o.ne']
  generalize Real.exp _ = x
  field_simp

end Word

end Grand.Weight
