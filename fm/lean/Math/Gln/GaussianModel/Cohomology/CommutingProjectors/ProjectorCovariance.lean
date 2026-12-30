import Gln.GaussianModel.Cohomology.CommutingProjectors.JointLaw
import Gln.GaussianModel.Cohomology.CommutingProjectors.OverlapMoments
import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.Main
noncomputable section
namespace GaussianCohomology.Spin
open RamanujanBound.Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace TensorProduct Function
variable {k R B ι : Type} [Field k] [OpField R] [Algebra k R] [Ring B] [Algebra k B] {X : RamanujanBound.Variety k} [X.Projective] [X.IsSmooth]
  (W : Window X B) (e : CorrespondenceSpace X X R) (μ s : ℝ)

structure IsState (ρ : ι → B →ₐ[k] R) : Prop where
  regular (i) : W.Regular (ρ i) 1
  com : Pairwise (Com on ρ)

structure Setup where
  ρ : Frame →[GaussianFoundations.Laurent.Sym] (ℕ → B →ₐ[k] R)
  T : Bool → Frame →[GaussianFoundations.Laurent.Sym] R ⊗[k] (B ⊗[k] B)
  proj : IsProj e
  state (a) : IsState W (ρ a)
  marginal (a) : Pairwise fun i j => e ⊚ pairCl W W (ρ a i) (ρ a j) 1 ⊚ e = μ • e
  trial (σ l) : IsTrial (W.prod W) (T σ l) ((sg σ * s) • e)

namespace Setup
variable {W e μ s} (S : Setup W e μ s) {t t' : Trial} {a b c : Frame} {i j m : ℕ} {v : R}

theorem apart {α} [MulAction GaussianFoundations.Laurent.Sym α] {z : α} (h : a ⫫ z) : S.ρ a i ⫫ z := (h.hom S.ρ).apply i

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Setup.apart)

theorem representationsCommute_of_sep : Sep a i b j → Com (S.ρ a i) (S.ρ b j)
  | .inl _ => .of_apart (by apart)
  | .inr ⟨e, n⟩ => e ▸ (S.state a).com n

abbrev rep (t : Trial) := both (S.ρ t.a t.i) (S.ρ t.b t.j)
def op (t : Trial) : R := ev (S.rep t) (S.T t.sign t.l)

theorem op_apart (h : t.Valid) (a : c ⫫ t.a) (b : c ⫫ t.b) (l : c ⫫ t.l) : c ⫫ S.op t :=
  (ev_apart ((S.representationsCommute_of_sep (.inl h.1)).apart (by apart) (by apart)) (by apart)).symm

theorem com_rep_both_of_avoids (h : t.Valid) (p : t.Avoids a i) (q : t.Avoids b j) (r : Sep a i b j) : Com (S.rep t) (both (S.ρ a i) (S.ρ b j)) :=
  have f {a i} (p : t.Avoids a i) : Com (S.ρ a i) (S.rep t) := fun x => (S.representationsCommute_of_sep (.inl h.1)).commute ((S.representationsCommute_of_sep p.2.1).symm x) ((S.representationsCommute_of_sep p.2.2).symm x)
  fun x => (S.representationsCommute_of_sep r).commute ((f p).symm x) ((f q).symm x)

variable [Module.Finite k B]

theorem correlation_singleton_op (h : t.Valid) (r : W.Regular (S.ρ t.a t.i) v) (r' : W.Regular (S.ρ t.b t.j) v) (l : t.l ⫫ v) :
    corr v [S.op t] = sg t.sign * (2 * s) * e ⬝ pairCl W W (S.ρ t.a t.i) (S.ρ t.b t.j) v := by
  obtain ⟨p, _, _⟩ := h
  have c := S.representationsCommute_of_sep (i := t.i) (j := t.j) (.inl p)
  simp only [corr, op]
  rw [(S.trial _ _).norm (c.regular r r') (by apart)]; simp; ring

theorem correlation_singleton_op_swap (h : t.Valid) (r' : W.Regular (S.ρ t.b t.j) v) (r : W.Regular (S.ρ t.a t.i) v) (l : t.l ⫫ v) :
    corr v [S.op t] = sg t.sign * (2 * s) * e ⬝ pairCl W W (S.ρ t.b t.j) (S.ρ t.a t.i) v := by
  rw [S.correlation_singleton_op h r r' l, (S.representationsCommute_of_sep (.inl h.1)).transpose r r', ← transpose_dot, S.proj.symm]

theorem correlation_cons_op (h : t.Valid) (p : t.Avoids c j) (n : t.j ≠ m) (bc : t.b ⫫ c) (bv : t.b ⫫ v) (lv : t.l ⫫ v) (r : W.Regular (S.ρ c j) v)
    (r' : W.Regular (S.ρ t.a t.i) v) {l : List R} {C : ℝ}
    (H : ∀ u, u = v ∨ u = v * S.op t → W.Regular (S.ρ c j) u → W.Regular (S.ρ t.b m) u → corr u l = C * e ⬝ pairCl W W (S.ρ c j) (S.ρ t.b m) u) :
    corr v (S.op t :: l) = sg t.sign * (2 * s * μ) * C * e ⬝ pairCl W W (S.ρ c j) (S.ρ t.a t.i) v := by
  have ⟨ab, _, lb⟩ := h
  have := p.1
  have c₁ := S.representationsCommute_of_sep (i := t.i) (j := t.j) (.inl ab)
  have c₂ := S.representationsCommute_of_sep (i := j) (j := m) (.inl bc.symm)
  have q i : W.Regular (S.ρ t.b i) v := by simpa using (((S.state t.b).regular i).apart (e := v) (fun _ => by apart) (by apart)).1
  obtain ⟨x, y⟩ := (S.trial t.sign t.l).apply (S.com_rep_both_of_avoids h p ⟨lb, .inl ab, .inr ⟨rfl, n⟩⟩ (.inl bc.symm)) (c₁.regular r' (q _)) (c₂.regular r (q _)) (by apart)
  rw [Window.regular_prod, c₂.left, c₂.right] at x
  rw [pairCl_tensor (S.representationsCommute_of_sep p.2.1) ((S.state _).com n) r' r ((S.state _).regular _) ((S.state _).regular _) (by apart), app_tensor, ← (S.representationsCommute_of_sep p.2.1).transpose r' r] at y
  have z (N : CorrespondenceSpace X X R) : e ⬝ pairCl W W (S.ρ t.b t.j) (S.ρ t.b m) 1 ⊚ e ⊚ N = μ * e ⬝ N := by
    simpa [dot_eq_trace, S.proj.symm] using congr(trace ($(S.marginal t.b n) ⊚ N))
  rw [corr, H _ (.inr rfl) x.1 x.2, H _ (.inl rfl) r (q _), op, pairCl, y]
  simp [z]; ring

theorem chain {n} {t : Fin (n + 1) → Trial} (p : Pairwise fun i j => (t i).a ⫫ (t j).a) (o : Pairwise (Trial.AreCompatible on t)) (h : ∀ i, (t i).Valid ∧ (t i).sign ∧ (t i).l ⫫ v)
    (q : ∀ i : Fin n, (t i.castSucc).b = (t i.succ).a ∧ (t i.succ).a ⫫ (t (.last n)).b ∧ (t i.succ).a ⫫ v)
    (r : W.Regular (S.ρ (t (.last n)).b (t (.last n)).j) v) (r' : W.Regular (S.ρ (t 0).a (t 0).i) v) :
    corr v (.ofFn (S.op ∘ t)) = (2 * s * μ) ^ n * (2 * s) * e ⬝ pairCl W W (S.ρ (t (.last n)).b (t (.last n)).j) (S.ρ (t 0).a (t 0).i) v := by
  induction n generalizing v with
  | zero => simpa [h] using S.correlation_singleton_op_swap (h 0).1 r r' (h 0).2.2
  | succ n ih =>
    obtain ⟨(b : (t 0).b = _), x, y⟩ := q 0
    have o' (i : Fin (n + 1)) : (t i.succ).AreCompatible (t 0) := o i.succ_ne_zero
    rw [List.ofFn_succ]
    refine (S.correlation_cons_op (m := (t (.succ 0)).i) (C := (2 * s * μ) ^ n * (2 * s)) (h 0).1 (o' (.last n)).2.2.2 ?_ (b ▸ x) (b ▸ y) (h 0).2.2 r r' fun u m r r' => ?_).trans
      (by simp only [h, sign_true, Fin.succ_last]; ring)
    · exact ((o' 0).2.2.1.2.2.resolve_left fun a => Frame.apart_frame.1 a 0 0 (by rw [b])).2
    have k {c : Frame} (a : c ⫫ v) (a' : c ⫫ S.op (t 0)) : c ⫫ u := by rcases m with rfl | rfl <;> apart
    rw [b] at r' ⊢
    exact ih (t := t ∘ Fin.succ) (fun _ _ n => p (by simpa)) (fun _ _ n => o (by simpa))
      (fun i => ⟨(h _).1, (h _).2.1, k (h _).2.2 (S.op_apart (h 0).1 (o' i).2.1.1.1 (o' i).2.1.2.1 (o' i).1)⟩)
      (fun i => ⟨(q i.succ).1, (q i.succ).2.1, k (q i.succ).2.2
        (S.op_apart (h 0).1 (p (by simp)) (b ▸ p ((Fin.succ_injective _).ne (by simp))) (o' _).2.2.1.1.symm)⟩) r r'

theorem dot_marginal (n : i ≠ j) : e ⬝ pairCl W W (S.ρ a i) (S.ρ a j) 1 = μ * trace e := by
  simpa [dot_eq_trace, S.proj.symm, trace_comm _ e, S.proj.idem] using congr(trace $(S.marginal a n))

private theorem ne_of_sep (h : Sep a i a j) : i ≠ j := (h.resolve_left fun a => Frame.apart_frame.1 a 0 0 rfl).2

def trials (p : 0 ≤ trace e) : Trials R (2 * s * μ) (trace e) where
  op := S.op
  loc a i := .range (S.ρ a i)
  nonneg := p
  smul γ t h := by simp [op, rep, smul_ev, (S.representationsCommute_of_sep (.inl h.1)).smul, Trial.copy]
  apart := by rintro _ _ _ _ ⟨_, rfl⟩ _; apart
  commute_apart := by rintro _ _ _ _ ⟨_, rfl⟩ _; apply Apart.commute; apart
  commute_loc := by rintro a _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ n; exact (S.state a).com n.symm _ _
  commute_op h a b l := commute_ev (by apart) ((S.representationsCommute_of_sep (.inl h.1)).commute (by simpa using a) (by simpa using b))
  splits h o := splittable_trials (fun _ => S.trial _ _) (fun i => (S.representationsCommute_of_sep (.inl (h i).1)).regular ((S.state _).regular _) ((S.state _).regular _))
    (fun i j n => S.com_rep_both_of_avoids (h i) (o n).2.1.1 (o n).2.1.2 (.inl (h j).1)) (fun _ _ n => by have := (o n).1; apart) fun i j => by
      refine ((S.representationsCommute_of_sep (.inl (h j).1)).apart (S.apart (Apart.hom _ ?_).symm) (S.apart (Apart.hom _ ?_).symm)).symm <;> obtain rfl | n := eq_or_ne i j
      exacts [(h i).2.1, (o n).2.1.1.1, (h i).2.2, (o n).2.1.2.1]
  pair {t t' σ σ' a b} h h' o := by
    have l {u} (m : u = 1 ∨ u = 1 * S.op t) : t'.l ⫫ u := by
      have := S.op_apart h.1 o.2.2.1.1 o.2.2.2.1 o.1.symm; rcases m with rfl | rfl <;> apart
    suffices ∃ i j, t.Avoids t.a i ∧ t.Avoids t.b j ∧ ∀ u, W.Regular (S.ρ t.a i) u → W.Regular (S.ρ t.b j) u → t'.l ⫫ u →
        corr u [S.op t'] = sg t'.sign * (2 * s) * e ⬝ pairCl W W (S.ρ t.a i) (S.ρ t.b j) u by
      obtain ⟨i, j, x, y, z⟩ := this
      rw [S.correlation_cons_op h.1 x (ne_of_sep y.2.2) h.1.1.symm (by apart) (by apart) ((S.state _).regular _) ((S.state _).regular _) fun u m r r' => z u r r' (l m),
        S.dot_marginal (ne_of_sep x.2.1).symm, h.2.1, h'.2.1]; ring
    obtain ⟨x, y⟩ | ⟨x, y⟩ : t.a = t'.a ∧ t.b = t'.b ∨ t.a = t'.b ∧ t.b = t'.a := by have := h.2.2; have := h'.2.2; grind only
    all_goals rw [x, y]
    exacts [⟨_, _, o.2.1.1, o.2.1.2, fun _ => S.correlation_singleton_op h'.1⟩, ⟨_, _, o.2.1.2, o.2.1.1, fun _ => S.correlation_singleton_op_swap h'.1⟩]
  cycle {n t} p o h := by
    have b : (t (.last _)).b = (t 0).a := by simp [h]
    rw [S.chain p o (fun i => ⟨(h i).1, (h i).2.1, by apart⟩) (fun i => ⟨by simp [h], b ▸ p (by simp), by apart⟩) ((S.state _).regular _) ((S.state _).regular _),
      b, S.dot_marginal (ne_of_sep (b ▸ (o (i := .last _) (j := 0) (by simp)).2.1.1.2.2))]
    ring

end Setup

theorem IsState.trace_eq_zero [Module.Finite k B] [AlgClosed R] {W : Window X B} {e : CorrespondenceSpace X X R} {μ : ℝ} {ρ : ℕ → B →ₐ[k] R} (h : IsState W ρ) (p : IsProj e)
    (t : 0 ≤ trace e) (n : μ ≠ 0) (m : Pairwise fun i j => e ⊚ pairCl W W (ρ i) (ρ j) 1 ⊚ e = μ • e) (z : ∀ x, app e x = 0) : trace e = 0 := by
  obtain ⟨ε, pos, H⟩ := (W.prod W).exists_trial
  obtain ⟨r, pos, l⟩ := exists_pos_mul_lt pos ‖μ • e‖
  choose T tr using fun σ : Bool => exists_trials (H R ((sg σ * (r * μ)) • e) (by simp [norm_smul, abs_of_pos pos] at l ⊢; linarith)).choose_spec
  obtain ⟨f, c⟩ := exists_copies ρ
  choose g c using c
  let S : Setup W e μ (r * μ) := ⟨f, T, p, fun a => c a ▸ ⟨fun i => (regular_smul _ (h.regular i)).1, fun _ _ n => (h.com n).map _⟩, fun a i j n => by
    simpa only [← c, pairCl, Pi.smul_apply, ← Com.smul (h.com n), (regular_smul _ (Com.regular (h.com n) (h.regular i) (h.regular j))).2] using m n, tr⟩
  obtain ⟨b, f, B, e, idem, com, a, a', ap, det⟩ := (S.trials t).overlap.exists_events (by have := mul_self_pos.2 n; nlinarith)
  replace com i a j x : Commute (B i a) (S.ρ (f a) j x) := .symm <|
    com ⟨fun a => S.ρ a j x, by simp⟩ (fun _ _ h => (S.trials t).loc_g h ⟨x, rfl⟩ (.inr rfl) h.symm) i a
  have reg i a j : W.Regular (S.ρ (f a) j) (B i a) := by simpa using ((S.state (f a)).regular j).idempotent (idem i a) (com i a j) (.one_right _)
  have ap' : f a ⫫ f a' := by apart
  have zero i j : moment (B i a * B j a') [(S.trials t).overlap.g (f a) (f a')] = 0 := by
    have q m n := pairCl_apart (reg i a m) (reg j a' n) (by apart)
    simp only [Window.regular_prod, (S.representationsCommute_of_sep (.inl ap')).left, (S.representationsCommute_of_sep (.inl ap')).right] at q
    refine tendsto_nhds_unique ((S.trials t).tendsto_mean (m := 0) ap' (IsIdempotentElem.mul_of_commute (Apart.commute (by apart)) (idem i a) (idem j a'))
      (fun m => Set.forall_mem_range.2 (q m 0).1.1.commute) (fun m => Set.forall_mem_range.2 (q 0 m).1.2.commute) fun m n l k => ?_) (by simp)
    simp only [apart_prod] at k
    exact (S.correlation_singleton_op (t := ⟨true, _, _, l, m, n⟩) ⟨ap', k.1, k.2.1⟩ (q m n).1.1 (q m n).1.2 k.2.2).trans (by simp [(q m n).2, dot_box, z])
  cases b; · simpa using e
  exact (det (Matrix.det_eq_zero_of_row_eq_zero 0 (zero 0))).elim

end GaussianCohomology.Spin
