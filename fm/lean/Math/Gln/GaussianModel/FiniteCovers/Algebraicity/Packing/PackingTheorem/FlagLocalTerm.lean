import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.ExponentialIntegral
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.LocalTermsLiouville

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
variable {E L : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L] {X Z : Flag L} {F G : Flag E}
  {A B C : L} {ε m : ℝ} {P : L → Prop} {j : Map E L}

theorem exp_near (sign : ε = 1 ∨ ε = -1) {d : ℝ} (h : d ∈ Icc 0 m) (l : m ≤ 1) : |ε * (exp (ε * d) - 1) - d| ≤ d * m := by
  have := abs_le.1 (abs_exp_sub_one_sub_id_le (x := ε * d) (by grind))
  rw [abs_le]
  rcases sign with rfl | rfl <;> constructor <;> linarith [mul_le_mul_of_nonneg_left h.2 h.1]

theorem Within.le_exp (h : Within m F) (one : rk (⊤ : E) = 1) (l : m ≤ 1) (sign : ε = 1 ∨ ε = -1) :
    1 + ε * F.mean + ‖F‖ ^ 2 / 2 - m ^ 3 ≤ ∫ y, exp (ε * y) ∂F.law := by
  have := integral_mono_ae (h.bdd.joint h.bdd (f := fun p => 1 + ε * p.1 + p.1 ^ 2 / 2 - m ^ 3)) (h.bdd.joint h.bdd (f := fun p => exp (ε * p.1)))
    ((ae_fst F F h.lawSupportedIn_Icc_zero).mono fun p k => by
      have e : |ε * p.1| = p.1 := by grind
      have := (abs_le.1 (exp_bound (e.le.trans (k.2.trans l)) (n := 3) (by simp))).1
      rw [e] at this
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      dsimp only
      rcases sign with rfl | rfl <;> linarith [pow_le_pow_left₀ k.1 k.2 3, pow_nonneg k.1 3])
  rw [integral_fst F F fun y => exp (ε * y), integral_quad F F (1 / 2) 0 0 ε 0 (1 - m ^ 3), one] at this
  linarith

theorem induce_add [CompleteSpace L] (X Z : Flag L) (A) : X.map (induce ⊥ A) + Z.map (induce ⊥ A) ≤ (X + Z).map (induce ⊥ A) :=
  le_map_add fun _ _ => induce_bot_inf ..

namespace Fresh
variable (h : Fresh P j)
include h

theorem rk_eq (e) : rk (j e) = rk (⊤ : L) * rk e := by simpa using h.indep e h.lat.top

theorem inf_sup (b : P B) (e e') : B ⊓ j e ⊔ B ⊓ j e' = B ⊓ j (e ⊔ e') := by
  have := rk_sup_add_inf (B ⊓ j e) (B ⊓ j e')
  rw [← inf_inf_distrib_left, ← h.inf] at this
  refine eq_of_le_of_rk_le (le_inf_sup.trans (inf_le_inf_left _ (j.le_sup ..))) ?_
  simp only [h.indep _ b] at this ⊢
  linear_combination rk B * rk_sup_add_inf e e' - this

theorem distrib (b : P B) (c : P C) (e) : B ⊓ C ⊔ B ⊓ j e = B ⊓ (C ⊔ j e) := by
  have x := rk_sup_add_inf (B ⊓ C) (B ⊓ j e)
  have y := rk_sup_add_inf B (C ⊔ j e)
  rw [← inf_inf_distrib_left, ← inf_assoc] at x
  rw [← sup_assoc] at y
  refine eq_of_le_of_rk_le le_inf_sup ?_
  linear_combination y - x + rk_sup_add_inf C (j e) - rk_sup_add_inf (B ⊔ C) (j e) - h.indep e b - h.indep e c + h.indep e (h.lat.inf b c) +
    h.indep e (h.lat.sup b c) + (rk e - 1) * rk_sup_add_inf B C

theorem induce_sup (b : P B) (A e e') : induce A B (j (e ⊔ e')) = induce A B (j e) ⊔ induce A B (j e') := by
  ext; simp only [val_induce, Between.val_sup, inf_comm _ B, ← h.inf_sup b]; exact sup_sup_distrib_right ..

protected theorem induce (a : P A) (b : P B) (l : A ≤ B) : Fresh (fun C : Between A B => P C.1) ((induce A B).comp j) := by
  have indep {C : Between A B} (e) (c : P C.1) : rk (C ⊓ induce A B (j e)) = rk C * rk e := by
    have x := rk_sup_add_inf C (induce A B (j e))
    have y := rk_sup_add_inf C.1 (B ⊓ j e)
    rw [← inf_assoc, inf_eq_left.2 C.le, h.indep e b, h.indep e c] at y
    rw [rk_induce l, inf_comm (j e), inf_comm (j e), h.indep e a, h.indep e b, Between.rk_def (C ⊔ _), Between.val_sup, val_induce,
      sup_left_comm, sup_eq_left.2 C.ge, sup_comm, inf_comm (j e)] at x
    have z : rk (A ⊓ B) = rk A := by rw [inf_eq_left.2 l]
    rw [Between.rk_def C, z] at x ⊢
    linarith
  have rank (e) : rk (induce A B (j e)) = rk (⊤ : Between A B) * rk e := by simpa using indep (C := ⊤) e b
  refine ⟨⟨h.lat.inf a b, b, h.lat.inf, h.lat.sup⟩, h.closed.preimage Between.isometry.continuous,
    fun e e' => eq_of_le_of_rk_le (Map.inf_le ..) ?_, indep⟩
  have := rk_sup_add_inf (induce A B (j e)) (induce A B (j e'))
  simp only [← h.induce_sup b, Map.comp_apply, rank] at this ⊢
  linear_combination this - rk (⊤ : Between A B) * rk_sup_add_inf e e'

variable (old : X.In P)
include old

theorem joint_eq (F : Flag E) : joint X (F.map j) = X.law.prod F.law := Flag.joint_eq _ _ fun s t => by
  rw [measureReal_prod_prod]; simp [h.indep _ (old s)]

theorem mean_eq (F : Flag E) : (F.map j).mean = rk (⊤ : L) * F.mean := by
  rw [← mean_snd X, h.joint_eq old, integral_fun_snd fun x : ℝ => x, law_univ]; rfl

variable [CompleteSpace L]

theorem val_add_top (F : Flag E) (r) : val r (X + F.map j) ⊤ = val r X ⊤ * ∫ y, exp (r * y) ∂F.law := by
  rw [val_top, val_top, integral_law_add _ _ _, h.joint_eq old, ← integral_prod_mul]
  simp only [mul_add, exp_add]

theorem map_add (a : P A) (b : P B) (l : A ≤ B) (F : Flag E) :
    (X + F.map j).map (induce A B) = X.map (induce A B) + F.map ((induce A B).comp j) := by
  have le (A B) (b : P B) : (X + F.map j).map (induce A B) ≤ X.map (induce A B) + (F.map j).map (induce A B) := map_add_le fun s t => by
    ext; simp only [Flag.map_apply, val_induce, Between.val_sup, inf_comm _ B, ← h.distrib b (old s)]; exact sup_sup_distrib_right ..
  have e {B} (b : P B) : (X + F.map j).meanOn B = X.meanOn B + (F.map j).meanOn B :=
    le_antisymm (by simpa [mean_induce] using mean_mono (le ⊥ B b)) (le_meanOn_add ..)
  exact (isQuot_induce l).map_add (e a) (e b)

variable [CompleteSpace E]

theorem assoc (F G : Flag E) : X + (F + G).map j = X + F.map j + G.map j := by
  refine add_eq (fun a b => ?_) (by simp only [mean_add, h.mean_eq old]; linarith)
  let f := induce ⊥ (X a)
  have x : const a ≤ X.map f := Flag.le_def.2 fun t => by
    rw [Flag.const_apply]; split_ifs with l
    exacts [Between.le_def.2 (by simp [f, X.antitone l]), bot_le]
  have y : ((F + G).map (f.comp j)).shift a ≤ (X + F.map j + G.map j).map f := calc
    _ ≤ (F.map (f.comp j) + G.map (f.comp j)).shift a := comp_mono _ (map_add_le fun _ _ => h.induce_sup (old a) ..)
    _ = const a + (F.map j).map f + (G.map j).map f := by rw [add_comm (const a), Flag.add_const, shift_add]; rfl
    _ ≤ _ := (add_le_add_left ((add_le_add_left x _).trans (induce_add _ _ _)) _).trans (induce_add _ _ _)
  simpa [Between.le_def, f, inf_comm] using y (a + b)

theorem term (one : rk (⊤ : E) = 1) (b : Bdd X) (sign : ε = 1 ∨ ε = -1) :
    Term j (val ε X) fun F A => ε * (val ε (X + F.map j) A - val ε X A) := by
  have bd {m} {F : Flag E} (f : Within m F) := b.add (f.map j).bdd
  have lo {m} {F : Flag E} (f : Within m F) : X ≤ X + F.map j := le_add_of_nonneg_right (f.map j).nonneg
  have hi {m} {F : Flag E} (f : Within m F) : X + F.map j ≤ X.shift m := by simpa using add_le_add_right (f.map j).le X
  have fresh (e) : val ε X (j e) = val ε X ⊤ * rk e := by
    rw [val_eq (Y := X) (rk_nonneg e) fun t => by rw [h.indep e (old t), mul_comm], val_top, mul_comm]
  have copy : IsCopy j := ⟨j.bot, j.top, h.inf⟩
  refine ⟨one, copy, b.val_mono ε, fresh, by simp, fun f g le l => ?_, fun {s} A s0 s1 => ?_, fun {m F} l f => ?_, fun {m F G} A l f g => ?_,
    fun {m F a} A l f a0 a1 => ?_⟩
  · linarith [(bd f).val_incr (bd g) (add_le_add_right (Flag.map_mono j le) X) l ε]
  · have := mul_le_mul_of_nonneg_right (exp_near sign ⟨s0, le_rfl⟩ s1) (abs_nonneg (val ε X A))
    rw [← abs_mul, abs_of_nonneg (val_nonneg ..)] at this
    rw [Flag.map_const, Flag.add_const, val_shift]
    convert this using 2 <;> ring
  · have := integral_mono_ae (f.bdd.integrable (f := fun y => ε * exp (ε * y))) (f.bdd.integrable (f := fun y => y + (m ^ 2 + ε)))
      (Eventually.mono f.lawSupportedIn_Icc_zero fun y k => by dsimp only; nlinarith [(abs_le.1 (exp_near sign k l)).2, k.2, f.pos])
    rw [integral_const_mul, integral_add F.integrable (integrable_const _), integral_const, law_univ, one, one_smul, ← mean] at this
    rw [h.val_add_top old]
    linarith [mul_le_mul_of_nonneg_left this (val_nonneg ε X ⊤)]
  · have ge (C) : (1 - m) * val ε X C ≤ val ε (X + F.map j) C := by
      have x := b.val_incr (bd f) (lo f) (bot_le (a := C)) ε
      have y := (bd f).val_incr (b.shift m) (hi f) (bot_le (a := C)) ε
      have p := val_nonneg ε X C
      simp only [val_bot, val_shift] at x y
      rcases sign with rfl | rfl
      exacts [by nlinarith [f.pos], by nlinarith [add_one_le_exp (-1 * m)]]
    have u := (bd f).map (induce ⊥ A)
    have v := (g.map j).map (induce ⊥ A)
    have x := (u.add v.bdd).integral_le (((bd f).add (g.map j).bdd).map _) rfl (fun t => rk_mono (induce_add _ _ A t)) ε
    rw [← val, ← h.assoc old, integral_law_add _ _ _] at x
    have y := integral_mono_ae (u.joint v.bdd (f := fun p => ε * exp (ε * p.1) + (1 - m) * (exp (ε * p.1) * p.2)))
      (u.joint v.bdd (f := fun p => ε * exp (ε * (p.1 + p.2)))) ((ae_snd _ _ v.lawSupportedIn_Icc_zero).mono fun p k => by
        simp only [mul_add, exp_add]
        linear_combination exp (ε * p.1) * (abs_le.1 (exp_near sign k l)).1)
    rw [integral_add (u.joint v.bdd) (u.joint v.bdd)] at y
    simp only [integral_const_mul] at y
    rw [integral_fst _ _ fun y => exp (ε * y), ← val] at y
    have z := (integrates_layers (X := Prod.snd) (f := fun p : ℝ × ℝ => exp (ε * p.1)) measurable_snd (by fun_prop) (u.joint v.bdd)
      (u.joint v.bdd)).on (g := fun t => val ε (X + F.map j) (A ⊓ j (G t))) (measurableSet_Ioi (a := 0)) fun t => by
        rw [← val_step, integral_fst _ _ fun y => exp (ε * y), ← val, (bd f).val_induce bot_le]
        rcases le_or_gt t 0 with l | l
        · simp [l, g.top l]
        · simp [l, l.not_ge, inf_comm]
    have falls := falls_dot copy (b.val_mono ε) val_bot (g.mono (by linarith))
    have c := integral_mono (((falls A).integrableOn 0).const_mul (1 - m)) z.1 fun t => ge _
    have d := integral_mono ((falls A).integrableOn 0) ((falls ⊤).integrableOn 0) fun t => b.val_mono ε (inf_le_inf_right _ le_top)
    have e := g.meanOn_eq ⊤
    simp only [top_inf_eq, fresh, integral_const_mul, meanOn_top] at c d e
    rw [z.2, ← dot] at c
    rw [← e, ← dot] at d
    replace d := d.trans (mul_le_mul_of_nonneg_left (g.mean_le one) (val_nonneg ..))
    have p : 0 ≤ dot j (val ε X) G A := integral_nonneg (falls A).nonneg
    linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.2 l), mul_le_mul_of_nonneg_left d f.pos, mul_nonneg (sq_nonneg m) p]
  · have a2 := sub_pos.2 a1
    have e : X + (a • F).map j = a • (X + F.map j) + (1 - a) • X := add_eq (fun s t => by
      refine le_trans ?_ (inf_le_add _ _ (a := a * s + t) (b := (1 - a) * s) (by linarith))
      rw [Flag.map_smul, Flag.smul_apply _ a0, Flag.smul_apply _ a0, Flag.smul_apply _ a2, mul_div_cancel_left₀ _ a2.ne']
      exact le_inf (inf_le_add _ _ (le_of_eq (by field_simp))) inf_le_left) (by simp [mean_smul, a0.le, a2.le]; linarith)
    have u := b.map (induce ⊥ A)
    have v := (bd f).map (induce ⊥ A)
    have x := ((v.smul a).add (u.smul (1 - a))).integral_le ((bd (f.smul a0.le)).map (induce ⊥ A)) rfl
      (fun t => rk_mono (by rw [e, ← Flag.map_smul, ← Flag.map_smul]; exact induce_add _ _ A t)) ε
    rw [← val, integral_law_add _ _ _, smul_eq ((X + F.map j).map (induce ⊥ A)) a0.le, smul_eq _ a2.le, integral_joint_comp _ _ _ _ _] at x
    have y := integral_mono_ae (v.joint u (f := fun p => a * ε * exp (ε * p.1) + (ε - a * ε - 2 * m ^ 2) * exp (ε * p.2)))
      (v.joint u (f := fun p => ε * exp (ε * (a * p.1 + (1 - a) * p.2)))) (by
        filter_upwards [ae_swap (le_iff_ae.1 (Flag.map_mono (induce ⊥ A) (lo f))),
          ae_le_shift ((Flag.map_mono (induce ⊥ A) (hi f)).trans (map_shift ..).le)] with ⟨p, q⟩ k k'
        obtain ⟨d, rfl⟩ : ∃ d, p = q + d := ⟨p - q, by ring⟩
        have d0 : 0 ≤ d := by simpa using k
        have dm : d ≤ m := by simpa using k'
        have ad : a * d ≤ m := by nlinarith
        have m0 := f.pos
        simp only [show a * (q + d) + (1 - a) * q = q + a * d by ring, mul_add ε, exp_add]
        linear_combination exp (ε * q) * (a * (abs_le.1 (exp_near sign ⟨d0, dm⟩ l)).2 +
          (abs_le.1 (exp_near sign ⟨by positivity, ad⟩ l)).1 + 2 * m * ad))
    rw [integral_add (v.joint u) (v.joint u)] at y
    simp only [integral_const_mul] at y
    rw [integral_fst _ _ fun y => exp (ε * y), integral_snd _ _ fun y => exp (ε * y), ← val, ← val] at y
    linarith [mul_le_mul_of_nonneg_left (b.val_mono ε (le_top (a := A))) (sq_nonneg m)]

theorem term_smul (one : rk (⊤ : E) = 1) (b : Bdd X) {θ r : ℝ} (p : 0 < θ) (sign : ε = 1 ∨ ε = -1) (e : ε * θ⁻¹ = r) :
    Term j (val r X) fun F A => ε * (val r (X + (θ • F).map j) A - val r X A) := by
  have q := (inv_pos.2 p).le
  simpa only [← e, ← val_smul q, Flag.smul_add _ _ q, Flag.map_smul, Flag.smul_smul _ q p.le, inv_mul_cancel₀ p.ne', Flag.one_smul] using
    h.term (old.smul h.lat θ⁻¹) one (b.smul _) sign

end Fresh
end FiniteCoverTheory.Pack
