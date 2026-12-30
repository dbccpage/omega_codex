import Gln.GaussianModel.AllRanks.Base.Jensen
import Gln.GaussianModel.AllRanks.Theta.LinearMean
import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

section
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Λ : ℝ} {A B Y : L.Sub Unit} {S : Set Site}

theorem tiltHt_sup_inf (l : 0 ≤ Λ) (X Y : L.Sub ι) : tiltHt Λ (X ⊔ Y) + tiltHt Λ (X ⊓ Y) ≤ tiltHt Λ X + tiltHt Λ Y :=
  (isConvex_moved (p := {X : L.Sub ι | Bdl X}) (d := ht) (fun _ => ht_nonneg) l ⟨fun _ a _ => Bdl.sup a, fun _ a _ => Bdl.inf a⟩ ⟨⊤, Bdl.top⟩
    (fun _ a _ => ht_sup_add_inf a) .univ).sup_inf trivial trivial

theorem tiltHt_le_target (l : 0 ≤ Λ) (A : L.Sub Unit) : tiltHt Λ A ≤ Λ * (1 - rk A) := by
  simpa [dist_comm ⊤ A, dist_of_le] using tiltHt_le_dist l (Class.top _) A

theorem tiltHt_mul (p : 0 < Λ) (i : Indep A B) : tiltHt Λ (A ⊔ B) ≤ (1 - rk B) * tiltHt Λ A + 2 * (1 - rk A) * tiltHt Λ B := by
  obtain ⟨S, oA, oB⟩ := i
  obtain ⟨A', a, oA', eA⟩ := exists_tiltHt' p.le A
  obtain ⟨B', b, oB', eB⟩ := exists_tiltHt' p.le B
  replace oA' := oA' _ oA
  replace oB' := oB' _ oB
  have d₁ := dist_sup_pow (On.indep_compl oA' oB) (On.indep_compl oA oB)
  have d₂ := dist_sup_pow (On.indep_compl oA' oB').symm (On.indep_compl oA' oB).symm
  simp only [show ∀ X : L.Sub Unit, X.pow Unit = X by simp, sup_comm _ A'] at d₁ d₂
  have := tiltHt_le p.le (Bdl.sup a b) (A ⊔ B)
  have top := tiltHt_le_target p.le A
  have a0 := ht_nonneg a
  have b0 := ht_nonneg b
  rw [(On.indep_compl oA' oB').ht_sup a b] at this
  rw [← eA] at top ⊢
  rw [← eB]
  refine le_of_mul_le_mul_left ?_ p
  linear_combination Λ * (this + Λ * (dist_triangle (A' ⊔ B') (A' ⊔ B) (A ⊔ B) + d₁ + d₂)) +
    (ht B' + Λ * dist B' B) * (top + Λ * neg_le_of_abs_le (abs_rk_sub_le A' A)) + ht A' * (b0 + Λ * neg_le_of_abs_le (abs_rk_sub_le B' B))

theorem tiltHt_layer (p : 0 < Λ) (l : A ≤ Y) (b : Bdl B) (oA : On S A) (oY : On S Y) (oB : On Sᶜ B) : tiltHt Λ (A ⊔ Y ⊓ B) ≤
    (1 - rk B) * tiltHt Λ A + rk B * tiltHt Λ Y + 2 * ht B * (rk Y - rk A + tiltHt Λ Y / Λ) := by
  obtain ⟨A', Y', a, y, le, oA', oY', eA, eY⟩ : ∃ A' Y', Bdl A' ∧ Bdl Y' ∧ A' ≤ Y' ∧ On S A' ∧ On S Y' ∧ ht A' + Λ * dist A' A ≤ tiltHt Λ A ∧
      ht Y' + Λ * dist Y' Y ≤ tiltHt Λ Y := by
    obtain ⟨A', a, oA', eA⟩ := exists_tiltHt' p.le A
    obtain ⟨Y', y, oY', eY⟩ := exists_tiltHt' p.le Y
    have e : dist (A' ⊔ Y') (A ⊔ Y) + dist (A' ⊓ Y') (A ⊓ Y) ≤ dist A' A + dist Y' Y := by
      simp only [dist_eq_excess_add_excess]; linarith [Hulls.excess_submodular₄ A' A Y' Y, Hulls.excess_submodular₄ A A' Y Y']
    rw [sup_eq_right.2 l, inf_eq_left.2 l] at e
    exact ⟨A' ⊓ Y', A' ⊔ Y', Bdl.inf a y, Bdl.sup a y, inf_le_sup, (On S).inf (oA' S oA) (oY' S oY), (On S).sup (oA' S oA) (oY' S oY),
      by linear_combination Λ * e + ht_sup_add_inf a y + eA + eY + tiltHt_le p.le (Bdl.sup a y) Y,
      by linear_combination Λ * e + ht_sup_add_inf a y + eA + eY + tiltHt_le p.le (Bdl.inf a y) A⟩
  have r {A Y : L.Sub Unit} (l : A ≤ Y) (oA : On S A) (oY : On S Y) : rk (A ⊔ Y ⊓ B) = rk A + rk B * (rk Y - rk A) := by
    simpa using rk_sup_inf_pow (On.indep_compl oY oB) (On.indep_compl oA oB) l
  have d : dist (A' ⊔ Y' ⊓ B) (A ⊔ Y ⊓ B) = (1 - rk B) * dist A' A + rk B * dist Y' Y := by
    simp only [dist_eq_two_mul_excess, exc]
    rw [sup_sup_sup_comm, ← (On.indep_compl oY' oB).sup_inf (On.indep_compl oY oB), r (sup_le_sup le l) (by in_class) (by in_class), r l oA oY, r le oA' oY']
    ring
  have s := ht_sup_add_inf a (Bdl.inf y b)
  rw [← inf_assoc, inf_eq_left.2 le, (On.indep_compl oY' oB).ht_inf y b, (On.indep_compl oA' oB).ht_inf a b] at s
  have b0 := ht_nonneg b
  have r0 := rk_nonneg B
  have r1 := sub_nonneg.2 (rk_le_one B)
  have gap : rk Y' - rk A' ≤ 2 * (rk Y - rk A + tiltHt Λ Y / Λ) := le_of_mul_le_mul_left (by
    linear_combination eA + eY + ht_nonneg a + ht_nonneg y + tiltHt_le_add p.le A Y - 2 * mul_div_cancel₀ (tiltHt Λ Y) p.ne' +
      Λ * (dist_of_le l + le_of_abs_le (abs_rk_sub_le Y' Y) + neg_le_of_abs_le (abs_rk_sub_le A' A))) p
  linear_combination tiltHt_le p.le (Bdl.sup a (Bdl.inf y b)) (A ⊔ Y ⊓ B) + Λ * d + s + (1 - rk B) * eA + rk B * eY + ht B * gap

end

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {f g : Ω.Sub Unit → ℝ} {A N S : Ω.Sub Unit} {ν c t : ℝ}

def below (k : SubField Ω) (N : Ω.Sub Unit) : Set (Ω.Sub Unit) := {X | k X ∧ X ≤ N}

theorem isSublattice_below : IsSublattice (below k N) :=
  ⟨fun _ a _ b => ⟨k.sup a.1 b.1, sup_le a.2 b.2⟩, fun _ a _ b => ⟨k.inf a.1 b.1, inf_le_left.trans a.2⟩⟩

theorem isStep_of_isMinimiser (h : IsMinimiser k t⁻¹ N A S) (p : 0 < t) : IsStep (below k N) (N ⊓ A) t S := ⟨⟨h.mem, h.le⟩, fun {X} x => by
  have := mul_le_mul_of_nonneg_left (h.cost_minimiser_excess_add_le x.1) p.le
  rw [mul_add, mul_add, mul_inv_cancel_left₀ p.ne', mul_inv_cancel_left₀ p.ne', excess_of_ge₂ h.le, excess_of_ge₂ x.2] at this
  rw [Hulls.excess_inf_right_of_le₂ h.le, Hulls.excess_inf_right_of_le₂ x.2]; linarith⟩

structure IsGauge (k F : SubField Ω) (f : Ω.Sub Unit → ℝ) : Prop where
  nonneg (A : Ω.Sub Unit) : 0 ≤ f A
  top : f ⊤ = 0
  bot : f ⊥ = 0
  perm (g : Equiv.Perm Site) {A : Ω.Sub Unit} : F A → f (perm g A) = f A
  sup_inf {A B : Ω.Sub Unit} : F A → F B → f (A ⊔ B) + f (A ⊓ B) ≤ f A + f B
  mul {A B : Ω.Sub Unit} : F A → F B → Indep A B → f (A ⊔ B) ≤ (1 - rk B) * f A + 2 * (1 - rk A) * f B
  jensen {N A : Ω.Sub Unit} {S : ℝ → Ω.Sub Unit} : F A → A ≤ N → (∀ t ∈ Set.Ioc 0 1, IsMinimiser k t⁻¹ N A (S t)) →
    IntervalIntegrable (fun t => f (S t)) volume 0 1 ∧ ∫ t in 0..1, f (S t) ≤ f A

namespace IsGauge

protected theorem add (h : IsGauge k F f) (h' : IsGauge k F g) : IsGauge k F fun A => f A + g A where
  nonneg A := add_nonneg (h.nonneg A) (h'.nonneg A)
  top := by simp [h.top, h'.top]
  bot := by simp [h.bot, h'.bot]
  perm g _ a := by rw [h.perm g a, h'.perm g a]
  sup_inf a b := by linarith [h.sup_inf a b, h'.sup_inf a b]
  mul a b i := by linarith [h.mul a b i, h'.mul a b i]
  jensen a l m := let ⟨i, x⟩ := h.jensen a l m; let ⟨j, y⟩ := h'.jensen a l m; ⟨i.add j, (intervalIntegral.integral_add i j).trans_le (add_le_add x y)⟩

protected theorem smul (h : IsGauge k F f) (p : 0 ≤ c) : IsGauge k F fun A => c * f A where
  nonneg A := mul_nonneg p (h.nonneg A)
  top := by simp [h.top]
  bot := by simp [h.bot]
  perm g _ a := by rw [h.perm g a]
  sup_inf a b := by linear_combination c * h.sup_inf a b
  mul a b i := by linear_combination c * h.mul a b i
  jensen a l m := let ⟨i, x⟩ := h.jensen a l m; ⟨i.const_mul c, (intervalIntegral.integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left x p)⟩

protected theorem sum {J : Type*} (s : Finset J) {f : J → Ω.Sub Unit → ℝ} (h : ∀ j, IsGauge k F (f j)) : IsGauge k F fun A => ∑ j ∈ s, f j A := by
  induction s using Finset.cons_induction with
  | empty => constructor <;> simp
  | cons j s n ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem comp (h : IsGauge k F f) {k' : SubField Ω'} (σ : SitedFieldEmbedding Ω' Ω) (m : ∀ A : Ω'.Sub Unit, F (σ A))
    (e : ∀ {Λ} {N A S : Ω'.Sub Unit}, IsMinimiser k' Λ N A S → IsMinimiser k Λ (σ N) (σ A) (σ S)) : IsGauge k' ⊤ fun A => f (σ A) where
  nonneg A := h.nonneg _
  top := by simpa using h.top
  bot := by simpa using h.bot
  perm g A _ := by simpa using h.perm g (m A)
  sup_inf _ _ := by simpa using h.sup_inf (m _) (m _)
  mul _ _ i := by simpa using h.mul (m _) (m _) (i.imp fun _ o => ⟨σ.on o.1, σ.on o.2⟩)
  jensen _ l s := h.jensen (m _) (σ.mono l) fun t z => e (s t z)

theorem le_of_above (h : IsGauge k F f) (n : k N) (a : F A) (l : A ≤ N) (one : 1 ≤ ν) (above : ν * exc N A ≤ rawHull k ν N A) [Complete Ω] :
    (1 - ν⁻¹) * f N ≤ f A := by
  have p := one_pos.trans_le one
  have le := inv_le_one_of_one_le₀ one
  obtain ⟨i, x⟩ := h.jensen a l fun t m => isMinimiser n (inv_nonneg.2 m.1.le) A
  refine le_trans ?_ ((intervalIntegral.integral_mono_interval (inv_nonneg.2 p.le) le le_rfl (.of_forall fun _ => h.nonneg _) i).trans x)
  rw [intervalIntegral.integral_congr (g := fun _ => f N) fun t m => ?_]
  · simp
  rw [Set.uIcc_of_le le] at m
  have z := inv_nonneg.2 ((inv_nonneg.2 p.le).trans m.1)
  exact congrArg f (minimiser_eq_self n z ((isMinimiser_self n p.le above).unnormalisedHull_self z (inv_le_of_inv_le₀ p m.1) le_rfl).ge)

end IsGauge
end Base

namespace General
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Base

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  (H : General v L) {Λ s : ℝ} {A N X Y : Ω.Sub Unit} {f g : P → ℝ}

noncomputable def linear : (P → ℝ) →ₗ[ℝ] ℝ := H.exists_linear.choose

theorem linear_le (b : f ∈ Mean.bounded P) (h : H.Le f s) : H.linear f ≤ s := H.exists_linear.choose_spec f b s h

theorem linear_frequently (b : f ∈ Mean.bounded P) (h : H.linear f < s) : ∃ᶠ y in H.filter, f y ≤ s := fun n => by
  have := H.linear_le (neg_mem b) ((H.le_const (-s)).mono (n.mono fun y n => by simpa using (not_le.1 n).le))
  rw [map_neg] at this; linarith

theorem linear_mono (a : f ∈ Mean.bounded P) (b : g ∈ Mean.bounded P) (h : ∀ ε > 0, ∀ᶠ y in H.filter, f y ≤ g y + ε) : H.linear f ≤ H.linear g := by
  simpa using H.linear_le (sub_mem a b) ((H.le_const 0).approx fun ε p => (h ε p).mono fun y h => by simp only [Pi.sub_apply]; linarith)

theorem bounded_tilt (p : 0 ≤ Λ) (A : Ω.Sub Unit) : H.tilt Λ A ∈ Mean.bounded P :=
  ⟨Λ, fun _ => (abs_of_nonneg (tiltHt_nonneg p _)).trans_le ((tiltHt_le_target p _).trans (mul_le_of_le_one_right p (by simp)))⟩

noncomputable def gauge (Λ : ℝ) (A : Ω.Sub Unit) : ℝ := H.linear (H.tilt Λ A)

theorem gauge_le (p : 0 ≤ Λ) (h : H.Le (H.tilt Λ A) s) : H.gauge Λ A ≤ s := H.linear_le (H.bounded_tilt p A) h

theorem isConvex_tilt (p : 0 ≤ Λ) (N) : IsConvex (below v.const N) Λ fun X => tiltHt Λ (H.emb X) :=
  ⟨p, fun x y => by rw [H.emb.map_sup x.1 y.1, H.emb.map_inf x.1 y.1]; exact tiltHt_sup_inf p .., fun x y => H.emb.dist_eq x.1 y.1 ▸ tiltHt_le_add p ..⟩

variable [IsRich Ω]

theorem gauge_const (p : 0 ≤ Λ) (c : v.const X) : H.gauge Λ X = tiltHt Λ (H.emb X) := by
  have e : H.tilt Λ X = fun _ => tiltHt Λ (H.emb X) := funext fun y => by rw [tilt, v.val_const y c]
  refine (H.gauge_le p (e ▸ H.le_const _)).antisymm (le_of_forall_gt_imp_ge_of_dense fun s l => ?_)
  simpa [e] using H.linear_frequently (H.bounded_tilt p X) l

theorem samples (n : v.const N) (a : v.field A) (l : A ≤ N) : Samples (below v.const N) A H.filter fun y => v.val y A :=
  ⟨H.rational.mono fun y r => ⟨⟨v.const_val r a, v.val_const y n ▸ (v.val y).mono a (v.const_le n) l⟩, (v.val y).rk_eq a⟩,
    fun x => by simpa only [v.val_const _ x.1] using (v.tendsto_excess_value (v.const_le x.1) a).mono_left H.le_far⟩

theorem isGauge (p : 0 < Λ) : IsGauge v.const v.field (H.gauge Λ) := by
  have b := H.bounded_tilt p.le
  refine ⟨fun A => ?_, ?_, ?_, fun g A a => ?_, fun {A B} x y => ?_, fun {A B} x y i => ?_, fun {N A S} a l m => ?_⟩
  · exact (map_zero _).ge.trans (H.linear_mono (zero_mem _) (b A) fun ε q => .of_forall fun y => add_nonneg (tiltHt_nonneg p.le _) q.le)
  · rw [H.gauge_const p.le (Class.top _), tiltHt_neutral p.le (by simp)]
  · rw [H.gauge_const p.le (Class.bot _), tiltHt_neutral p.le (by simp)]
  · refine le_antisymm ?_ ?_ <;> refine H.linear_mono (b _) (b _) fun ε q => H.rational.mono fun y r => ?_ <;>
      simp [tilt, (v.val y).map_perm g a, H.emb.map_perm g (v.const_val r a), q.le]
  · simp only [gauge, ← map_add]
    refine H.linear_mono (add_mem (b _) (b _)) (add_mem (b _) (b _)) fun ε q => ?_
    filter_upwards [H.rational, H.le_far ((((v.tendsto_val_sup x y).add (v.tendsto_val_inf x y)).const_mul Λ).eventually_le_const (u := ε) (by simpa))] with z r d
    have c := H.isConvex_tilt p.le ⊤
    have m {X} (x : v.field X) : v.val z X ∈ below v.const ⊤ := ⟨v.const_val r x, le_top⟩
    simp only [Pi.add_apply, tilt]
    linarith [c.sup_inf (m x) (m y), c.le_add (m (v.field.sup x y)) (isSublattice_below.1 (m x) (m y)),
      c.le_add (m (v.field.inf x y)) (isSublattice_below.2 (m x) (m y))]
  · simp only [gauge, ← smul_eq_mul _ (H.linear _), ← map_smul, ← map_add]
    refine H.linear_mono (b _) (add_mem (Submodule.smul_mem _ _ (b _)) (Submodule.smul_mem _ _ (b _))) fun ε q => H.rational.mono fun z r => ?_
    have x' := v.const_val r x
    have y' := v.const_val r y
    have := tiltHt_mul p (i.imp fun _ o => ⟨H.emb.on x' ((v.val z).on x o.1), H.emb.on y' ((v.val z).on y o.2)⟩)
    rw [H.emb.rk_eq x', H.emb.rk_eq y', (v.val z).rk_eq x, (v.val z).rk_eq y, ← H.emb.map_sup x' y', ← (v.val z).map_sup_of_indep x y i] at this
    exact this.trans (le_add_of_nonneg_right q.le)
  · have n := (m 1 (by simp)).source
    have := (H.samples n a l).jensen isSublattice_below ⟨Class.bot _, bot_le⟩ ⟨⟨n, le_rfl⟩, fun _ => And.right⟩ (H.isConvex_tilt p.le N)
      (fun _ => H.linear_frequently (b A)) fun t z => inf_eq_right.2 l ▸ isStep_of_isMinimiser (m t z) z.1
    have e : Set.EqOn (fun t => H.gauge Λ (S t)) (fun t => tiltHt Λ (H.emb (S t))) (.uIoc 0 1) := fun t z =>
      H.gauge_const p.le (m t (by simpa using z)).mem
    exact ⟨this.1.congr e.symm, (intervalIntegral.integral_congr_ae (.of_forall e)).trans_le this.2⟩

end Grand.General
