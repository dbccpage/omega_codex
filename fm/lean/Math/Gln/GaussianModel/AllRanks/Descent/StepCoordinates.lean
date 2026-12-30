import Gln.GaussianModel.AllRanks.Descent.CountGap
import Gln.GaussianModel.MaassForms.Descent.Main

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Descent Filter Topology
open Maass.Line (Problem sol count excess MarksOn Unmarked)

variable {k₀ k k' Ω : Lin} [Tensor k₀] [Tensor k] [Complete k] [Tensor k'] [Complete k'] [Tensor Ω] {G : HaarGroup} {P P' : Type}
  [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {C : Curve k G P} {C' : Curve Ω G P'}

structure IsOver (e : C.Ext C') (v : C'.Var) : Prop where
  const_eq : v.const = e.emb.range
  frames : ∀ T ∈ C.frames, e.frame T ∈ v.frames
  rational (y) : v.Rational (e.pt y)

abbrev pushed (e : C.Ext C') (M : Problem k G P) : Problem Ω G P' := Prod.map (·.push e.pt e.injective) (e.emb ·) '' M

abbrev scaled (j : SitedFieldEmbedding k₀ k) (t : ℝ) (M : Problem k₀ G P) : Problem k G P := Prod.map (t • ·) (j ·) '' M

def stepValue (C : Curve k G P) (M : Problem k G P) (w : ℝ) (y : P) : k.Sub Unit := Classical.epsilon (IsValue C M w y)

def Rescales (C : Curve k G P) (j : SitedFieldEmbedding k₀ k) (D : Curve k' G P) (j' : SitedFieldEmbedding k₀ k') (t : ℝ) : Prop :=
  ∀ (M : Problem k₀ G P) [Finite M] (w), count D (scaled j' t M) (t * w) = t * count C (Prod.map id (j ·) '' M) w

theorem Rescales.gap {D : Curve k' G P} {j : SitedFieldEmbedding k₀ k} {j' t} (h : Rescales C j D j' t) (p : 0 ≤ t) (M : Problem k₀ G P) [Finite M] (w E X) :
    gap D (scaled j' t M) (t * w) (t • E) (j' X) = t * gap C (Prod.map id (j ·) '' M) w E (j X) := by
  have a := h (insert (E, X) M) w
  have b := h (insert (E, ⊥) M) w
  simp only [scaled, Set.image_insert_eq, Prod.map_apply, Lax.map_bot, id] at a b
  simp only [Descent.gap, excess, a, b, h M w, Divisor.mass_smul, max_eq_left p, Emb.rk_eq]; ring

theorem thin_smul {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) {b : ℝ} (z : 0 < b) : ∀ᶠ α in thin G, ∀ t ∈ Set.Ioc 0 b, p (t • α) := by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨V, n, δ / b, by positivity, fun α a s l t i => h _ ?_ (fun g m => s (right_ne_zero_of_mul m)) fun g => ?_⟩
  · rw [← Divisor.mass_pos] at a ⊢; simpa [i.1, i.1.le]
  · rw [Divisor.smul_apply, max_eq_left i.1.le]
    exact (mul_le_mul_of_nonneg_right i.2 (α.nonneg g)).trans ((le_div_iff₀' z).1 (l g))

theorem smul_inv_smul_profile {t : ℝ} (p : 0 < t) (α : Profile G) : t • t⁻¹ • α = α := by ext; simp [p.le, p.ne']

theorem Rescales.gap_le {D : Curve k' G P} {j : SitedFieldEmbedding k₀ k} {j' t} (h : Rescales C j D j' t) (p : 0 < t) {M : Problem k₀ G P} [Finite M] {w y X ε} {α : Profile G}
    (l : Descent.gap C (Prod.map id (j ·) '' M) w ((t⁻¹ • α).about y) (j X) ≤ ε * (t⁻¹ • α).mass) :
    Descent.gap D (scaled j' t M) (t * w) (α.about y) (j' X) ≤ ε * α.mass := by
  rw [← smul_inv_smul_profile p α, Divisor.about_smul, h.gap p.le, Divisor.mass_smul, max_eq_left p.le]; nlinarith

theorem Rescales.isValue {D : Curve k' G P} {j : SitedFieldEmbedding k₀ k} {j' t} (h : Rescales C j D j' t) (p : 0 < t) {M : Problem k₀ G P} [Finite M] {w y X}
    (v : IsValue C (Prod.map id (j ·) '' M) w y (j X)) : IsValue D (scaled j' t M) (t * w) y (j' X) := fun ε e =>
  (thin_smul (v ε e) (inv_pos.2 p)).mono fun _ l => h.gap_le p (l _ ⟨inv_pos.2 p, le_rfl⟩)

variable [IsRich k] [Complete Ω] [IsRich Ω] {e : C.Ext C'} {v : C'.Var} {M : Problem k G P} [Finite M] {w : ℝ} {x y : P}

theorem count_pushed : count C' (pushed e M) w = count C M w := by
  obtain ⟨T, m, rfl, o⟩ := Line.exists_frame C M w
  have := Line.rk_sol (M := pushed e M) (e.mem m) (Set.forall_mem_image.2 fun z i => e.sites_eq m ▸ e.emb.on (o z i))
  rw [e.unit_eq m, e.width_eq m] at this
  refine mul_left_cancel₀ T.unit_pos.ne' ?_
  rw [← this, ← Line.rk_sol m o, ← e.emb.rk_eq]
  simp only [sol, iInf_image, Prod.map_fst, Prod.map_snd, e.K_push m, e.K_zero m, Hom.map_inf, Emb.map_iInf, Hom.map_sup]

theorem gap_pushed (α : Profile G) (X) : gap C' (pushed e M) w (α.about (e.pt y)) (e.emb X) = gap C M w (α.about y) X := by
  simp only [gap, excess, ← count_pushed (e := e)]
  simp [pushed, Set.image_insert_eq]

namespace IsOver
variable (h : IsOver e v)
include h

omit [IsRich k] [Complete Ω] [IsRich Ω] in
theorem const {ι : Type} [Finite ι] (X : k.Sub ι) : v.const (e.emb X) := h.const_eq ▸ e.emb.range_self X

omit [IsRich k] [Complete Ω] [IsRich Ω] in
theorem div (E : Divisor G P) : v.Div (E.push e.pt e.injective) := fun _ n => (Divisor.mem_range_of_push _ _ n).elim fun y e => e ▸ h.rational y

omit [IsRich k] [Complete Ω] [IsRich Ω] in
variable (M) in
theorem isMarking : v.IsMarking (pushed e M) :=
  ⟨Set.toFinite _, Set.forall_mem_image.2 fun _ _ => h.div _, Set.forall_mem_image.2 fun _ _ => h.const _⟩

theorem exists_value (u : Unmarked M y) (w) : ∃ X, IsValue C M w y X ∧ v.val (e.pt y) (v.markedStep (pushed e M) ⊤ w) = e.emb X := by
  obtain ⟨X, x⟩ := e.emb.range_apply.1 (h.const_eq ▸ v.const_val (h.rational y) (v.bdl_stepm_of_field (h.isMarking M) (Class.top _) w).1)
  refine ⟨X, fun ε p => ?_, x.symm⟩
  filter_upwards [gap_step (h.isMarking M) w p, u.thin] with α g d
  rw [← gap_pushed (e := e), x]
  exact g _ (Set.forall_mem_image.2 fun z i => by
    rw [← Divisor.push_about _ e.injective, disjoint_iff, Prod.map_fst, ← Divisor.push_inf, (d z i).eq_bot]; simp)

end IsOver

theorem isValue_stepValue (u : Unmarked M y) : IsValue C M w y (stepValue C M w y) := by
  obtain ⟨Ω, _, _, _, P', _, _, C', e, v, -, c, m, r⟩ := exists_full_var C
  exact Classical.epsilon_spec ((IsOver.exists_value ⟨c, m, r⟩ u w).imp fun _ => And.left)

namespace IsOver
variable (h : IsOver e v)
include h

theorem val_step (u : Unmarked M y) : v.val (e.pt y) (v.markedStep (pushed e M) ⊤ w) = e.emb (stepValue C M w y) := by
  obtain ⟨X, x, e⟩ := h.exists_value u w
  rw [e, x.unique (isValue_stepValue u)]

theorem isCoordinate_step {j : SitedFieldEmbedding k₀ k} {φ : Frobenius k₀} (sc : ∀ n, Rescales C j C (j.comp (φ.pow n)) (φ.q ^ n)) {M : Problem k₀ G P} [Finite M]
    (p : 0 ≤ w) {U : P → k₀.Sub Unit} (u : ∀ᶠ y in far G P, stepValue C (Prod.map id (j ·) '' M) w y = j (U y)) (x : P) :
    ∃ A, A 0 = v.markedStep (pushed e (Prod.map id (j ·) '' M)) ⊤ w ∧ IsCoordinate v (e.emb.comp j) φ (e.pt x) A fun g => U (g • x) := by
  have q (n : ℤ) : 0 < φ.q ^ n := zpow_pos (one_pos.trans φ.one_lt) n
  have k (n : ℤ) := h.isMarking (scaled (j.comp (φ.pow n)) (φ.q ^ n) M)
  have b n := v.bdl_stepm_of_field (k n) (Class.top _) (φ.q ^ n * w)
  have val (n : ℤ) : ∀ᶠ y in far G P, v.val (e.pt y) (v.markedStep (pushed e (scaled (j.comp (φ.pow n)) (φ.q ^ n) M)) ⊤ (φ.q ^ n * w)) =
      e.emb (j.comp (φ.pow n) (U y)) := by
    filter_upwards [u, Line.eventually_unmarked (Prod.map id (j ·) '' M), Line.eventually_unmarked (scaled (j.comp (φ.pow n)) (φ.q ^ n) M)] with y u a b
    rw [h.val_step b, ((sc n).isValue (q n) (u ▸ isValue_stepValue a)).unique (isValue_stepValue b)]
  refine ⟨fun n => v.markedStep (pushed e (scaled (j.comp (φ.pow n)) (φ.q ^ n) M)) ⊤ (φ.q ^ n * w), ?_, fun n => ⟨(b n).1, ?_⟩, b,
    ⟨w, fun n => (ht_step (k n) (mul_nonneg (q n).le p)).trans_eq (mul_comm ..)⟩, (equicontinuous_iff fun n => b n).2 fun ε pε => ?_⟩
  · simp [scaled, φ.pow_zero, show ∀ E : Divisor G P, (1 : ℝ) • E = E from fun E => by ext; simp, Function.id_def]
  · rw [farAt_map _ e.injective]
    exact tendsto_const_nhds.congr' (((tendsto_farAt x).eventually (val n)).mono fun g z => by simp only [← map_smul, z]; simp)
  filter_upwards [thin_smul (gap_step (h.isMarking (Prod.map id (j ·) '' M)) w pε) one_pos, thin_mass_pos] with α g m n
  have t := tendsto_far_of_injective e.pt e.injective
  refine oscLe_step (k n) m (t.frequently (Eventually.frequently ?_))
  filter_upwards [u, val n, Line.eventually_unmarked (Prod.map id (j ·) '' M), t.eventually
    ((Set.toFinite (pushed e (Prod.map id (j ·) '' M))).eventually_all.2 fun z _ => Divisor.eventually_disjoint ((φ.q ^ (n : ℤ))⁻¹ • α) z.1)] with y u z a d
  have := g _ ⟨inv_pos.2 (q n), inv_le_one_of_one_le₀ (one_le_zpow₀ φ.one_lt.le (by simp))⟩ _ d
  rw [h.val_step a, gap_pushed, u] at this
  rw [z, gap_pushed]
  exact ⟨h.rational y, (sc n).gap_le (q n) this⟩

omit h in
theorem _root_.Maass.Descent.AreCoordinates.exists_frame_over [Complete k₀] [IsRich k₀] {j : SitedFieldEmbedding k₀ k} {φ} {I : Type} {A} {b : I → _}
    (a : AreCoordinates v (e.emb.comp j) φ (e.pt x) A b) (f : C.IsFull) (f' : C'.IsFull) (p : 0 < w) : ∃ T ∈ C.frames, T.width = w ∧ T.Over j.range x := by
  obtain ⟨U, u, rfl, o⟩ := (Theorem.out a).frames f' p
  obtain ⟨T, t, w, -, -, z⟩ := exists_frame_below f e u.1 fun ψ => (e.emb.comp j).range_le.2 (fun _ _ _ => e.emb.range_self _) (o ψ)
  exact ⟨T, t, w, fun ψ => by simpa [← z] using o ψ⟩

end IsOver
end Grand.Descent
