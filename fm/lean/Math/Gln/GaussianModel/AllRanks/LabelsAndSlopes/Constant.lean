import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Gluing
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.SupportedClasses

namespace Grand.Label
open Limit Real Set
variable {n : ℕ} {P X : Type} [Classes n P] [NormedAddCommGroup X] {K : Type} [Fintype K] {g : P → X} {S Z : Set P} {c : Class P} {E D : P → ℝ}

namespace Cells
variable (C : Cells g S) {j : ℕ}

theorem mul_cls_eq (h : LivesOn c Z) (hD : Tame D) (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ C.union j) {W u v : P → ℝ}
    (tW : Tame fun p => W p * majorant p) (tu : Tame u) (tv : Tame v)
    (e : ∀ a ∈ C.centres j, ∃ w, ∃ U ∈ units P, ∀ p ∈ C.cell j a, W p = w ∧ v p = w * u p + U p) :
    c * cls D * cls v = c * cls (fun p => W p * D p) * cls u := by
  obtain ⟨χ, t, hχ⟩ := C.exists_split j
  have split {D : P → ℝ} (hD : Tame D) (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ C.union j) : c * cls D = ∑ a ∈ C.centres j, c * cls fun p => χ a p * D p := by
    rw [← Finset.mul_sum, ← cls_sum fun a _ => tame_mul (t a) hD]
    refine h.congr hD (.sum fun a _ => tame_mul (t a) hD) fun p hp => ?_
    by_cases z : D p = 0; · simp [z]
    rw [← Finset.sum_mul, (hχ p (sub p hp z)).1, one_mul]
  rw [split hD sub, split (tame_mul tW hD) fun p hp z => sub p hp (right_ne_zero_of_mul z), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨w, U, hU, e⟩ := e a ha
  replace e (p) (hp : p ∈ Z) (z : χ a p * D p ≠ 0) := e p ((hχ p (sub p hp (right_ne_zero_of_mul z))).2 a (left_ne_zero_of_mul z))
  have tU := (IsConvex.of_unit hU).tame
  rw [(h.mul_cls _).congr tv ((tu.mul w).add tU) fun p hp => (e p hp.1 hp.2).2, cls_add (tu.mul w) tU, cls_unit hU, add_zero, cls_real_mul,
    h.congr (tame_mul (t a) (tame_mul tW hD)) ((tame_mul (t a) hD).mul w) fun p hp => ?_, cls_real_mul w, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  rw [mul_left_comm]
  by_cases z : χ a p * D p = 0; · simp only [z, mul_zero]
  rw [(e p hp z).1]

theorem exists_near_lip {w : P → ℝ} (h : Lip g S w) : ∃ W : ℕ → P → ℝ, (BoundedTame Nat.cast fun j p => W j p * majorant p) ∧
    (∀ j, ∀ a ∈ C.centres j, ∀ p ∈ C.cell j a, W j p = w a) ∧
    ∀ u : ℕ → P → ℝ, BoundedTame Nat.cast u → NegligibleOn Nat.cast C.union fun j p => w p * u j p - W j p * u j p := by
  obtain ⟨B, h⟩ := h
  obtain ⟨W, t, e⟩ := C.exists_const fun a ha => (h a ha).1
  refine ⟨W, t, e, fun u hu => ((hu.size.negligible_mul ((Bounded.const B).mul_negligible C.small)).on _).of_le fun j p ⟨a, ha, hp⟩ => ?_⟩
  rw [← sub_mul, e j a ha p hp, norm_mul, norm_mul _ (u j p)]
  gcongr
  exact ((h p hp.1).2 a (C.mem ha)).trans ((mul_le_mul_of_nonneg_left hp.2 ((abs_nonneg _).trans (h p hp.1).1)).trans (le_abs_self _))

theorem exists_near_trivial {v : P → ℝ} (h : Trivial g S v) : ∃ V : ℕ → P → ℝ, BoundedTame Nat.cast V ∧
    (NegligibleOn Nat.cast C.union fun j p => v p - V j p) ∧
    ∀ {c Z j} {D : P → ℝ}, LivesOn c Z → Tame D → (∀ p ∈ Z, D p ≠ 0 → p ∈ C.union j) → c * cls D * cls (V j) = 0 := by
  obtain ⟨B, h⟩ := h
  choose! U u s l using fun j a ha => h a ha _ (C.pos j)
  obtain ⟨V, t, e⟩ := C.glue fun j a ha => ⟨(IsConvex.of_unit (u j a ha)).add (isConvex_majorant.const_mul (s j a ha).nonneg), s j a ha⟩
  refine ⟨V, t, ⟨_, (Bounded.const B).mul_negligible C.small, fun j p ⟨a, ha, hp, d⟩ => ?_⟩, fun {c Z j D} hc hD sub => ?_⟩
  · simpa only [e j a ha p hp d, Real.norm_eq_abs] using l j a (C.mem ha) p hp d
  · simpa using C.mul_cls_eq (W := fun _ => 0) hc hD sub (tame_majorant.mul 0) .zero (t.tame j)
      fun a ha => ⟨0, _, u j a (C.mem ha), fun p hp => by simpa using e j a ha p hp.1 hp.2⟩

end Cells

theorem sum_eq_zero_of_deep (hE : Tame E) (h0 : ∀ p, 0 ≤ E p) {w : K → P → ℝ} (hw : ∀ k, Supported E fun p => w k p * E p) (hD : Supported E D)
    {c : K → Class P} (h : ∀ J ≥ 0, ∀ D' : P → ℝ, Supported E D' → (∀ p, D' p ≠ 0 → D p ≠ 0 ∧ majorant p ≤ J * E p) →
      ∑ k, c k * cls (fun p => w k p * D' p) = 0) : ∑ k, c k * cls (fun p => w k p * D p) = 0 := by
  obtain ⟨M, hM⟩ := hD.le
  let r (j : ℕ) (p) := clip (exp (-j) * majorant p) (D p)
  have pos (j : ℕ) (p : P) : 0 ≤ exp (-j) * majorant p := (mul_pos (exp_pos _) (majorant_pos p)).le
  have b : BoundedSupported Nat.cast (fun _ => E) r :=
    ⟨(tame_majorant.bounded.mul negligible_exp.bounded).clip hD.tame.bounded, _, .const M, fun j p => (abs_clamp_le_abs (pos j p)).trans (hM p)⟩
  have bw (k) := b.label (w := fun _ => w k) hE.bounded (fun _ => h0) (hw k).bounded
  have small (k) : NegligibleSize Nat.cast fun j p => w k p * r j p := by
    obtain ⟨B, hB⟩ := (hw k).le
    refine ⟨_, (Bounded.const |B|).mul_negligible negligible_exp, fun j p => ?_⟩
    rw [norm_mul, mul_assoc]
    obtain e | e := (h0 p).eq_or_lt
    · rw [(b.supported j).eq_zero e.symm, norm_zero, mul_zero]; exact mul_nonneg (abs_nonneg _) (pos j p)
    have : ‖w k p‖ ≤ B := le_of_mul_le_mul_right (by simpa [abs_of_pos e] using hB p) e
    exact mul_le_mul (this.trans (le_abs_self _)) (abs_clip_le (pos j p)) (norm_nonneg _) (abs_nonneg _)
  refine eq_zero_of_negligible <| (Negligible.sum (s := .univ) fun k _ => (Bounded.const (c k)).mul_negligible ((bw k).tame.negligible_cls (small k))).congr fun j => ?_
  have := h (|M| / exp (-j)) (by positivity) _ (hD.sub (b.supported j)) fun p z => by
    have l : exp (-j) * majorant p < |D p| := lt_of_not_ge fun l => z (sub_eq_zero.2 (clamp_eq_self_of_abs_le l).symm)
    refine ⟨abs_pos.1 ((pos j p).trans_lt l), ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀' (exp_pos _)]
    exact l.le.trans ((hM p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (h0 p)))
  simp only [mul_sub, cls_sub (hD.label hE h0 (hw _)).tame ((bw _).tame.tame j), Finset.sum_sub_distrib] at this
  exact (sub_eq_zero.1 this).symm

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Separation
variable (σ : Separation g S E) (hE : Tame E) (h0 : ∀ p, 0 ≤ E p) (hD : Supported E D)
include σ hE h0 hD

theorem sum_eq_zero_of_cells {w : K → P → ℝ} (hw : ∀ k, Supported E fun p => w k p * E p) {c : K → Class P} (hc : ∀ k, LivesOn (c k) Z)
    (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ S) (small : ∀ S' ⊆ S, ∀ (C : Cells g S') (D : ℕ → P → ℝ), BoundedTame Nat.cast D →
      (∀ k, BoundedTame Nat.cast fun j p => w k p * D j p) → (∀ j, ∀ p ∈ Z, D j p ≠ 0 → p ∈ C.union j) →
      Negligible Nat.cast fun j => ∑ k, c k * cls fun p => w k p * D j p) : ∑ k, c k * cls (fun p => w k p * D p) = 0 := by
  refine sum_eq_zero_of_deep hE h0 hw hD fun J hJ D' hD' deep => ?_
  let S' := {p ∈ S | majorant p ≤ J * E p}
  obtain ⟨Γ, _, C, ψ, t, mem, cover⟩ := (σ.mono (S' := S') (sep_subset _ _) hJ fun _ hp => hp.2).exists_cells
  have key (s : Finset Γ) (D : ℕ → P → ℝ) (b : BoundedTame Nat.cast D) (bw : ∀ k, BoundedTame Nat.cast fun j p => w k p * D j p)
      (h : ∀ j, ∀ p ∈ Z, D j p ≠ 0 → p ∈ S' ∧ ∃ γ ∈ s, ψ γ j p = 1) : Negligible Nat.cast fun j => ∑ k, c k * cls fun p => w k p * D j p := by
    induction s using Finset.cons_induction generalizing D with
    | empty =>
      refine Negligible.zero.congr fun j => (Finset.sum_eq_zero fun k _ => (hc k).mul_eq_zero fun p hp => mul_eq_zero_of_right _ ?_).symm
      simpa using h j p hp
    | cons γ s _ ih =>
      have bψ (k) : BoundedTame Nat.cast fun j p => w k p * (ψ γ j p * D j p) := (bounded_mul (t γ) (bw k)).congr fun _ _ => mul_left_comm ..
      have a₁ := small S' (sep_subset _ _) (C γ) _ (bounded_mul (t γ) b) bψ fun j p hp z =>
        mem γ j p (h j p hp (right_ne_zero_of_mul z)).1 (left_ne_zero_of_mul z)
      have a₂ := ih _ (b.sub (bounded_mul (t γ) b)) (fun k => ((bw k).sub (bψ k)).congr fun _ _ => (mul_sub ..).symm) fun j p hp z => by
        obtain ⟨m, γ', m', e⟩ := h j p hp fun e => z (by simp [e])
        exact ⟨m, γ', (Finset.mem_cons.1 m').resolve_left fun a => z (by simp [← a, e]), e⟩
      simpa only [mul_sub, cls_sub ((bw _).tame _) ((bψ _).tame _), Finset.sum_sub_distrib, add_sub_cancel] using a₁.add a₂
  refine eq_zero_of_negligible (key .univ _ hD'.tame.bounded (fun k => (hD'.label hE h0 (hw k)).tame.bounded) fun j p hp z => ?_)
  have m : p ∈ S' := ⟨sub p hp (deep p z).1, (deep p z).2⟩
  exact ⟨m, by simpa using cover j p m⟩

theorem sum_eq_zero (hc : LivesOn c Z) (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ S) {w u : K → P → ℝ} (hw : ∀ k, Supported E fun p => w k p * E p)
    (lip : ∀ k, Lip g S (w k)) (tu : ∀ k, Tame (u k)) (triv : Trivial g S fun p => ∑ k, w k p * u k p) :
    ∑ k, c * cls (u k) * cls (fun p => w k p * D p) = 0 := by
  refine σ.sum_eq_zero_of_cells hE h0 hD hw (fun k => hc.mul_right _) sub fun S' s C D b bw mem => ?_
  choose W tW eW nW using fun k => C.exists_near_lip ((lip k).mono s)
  obtain ⟨V, tV, nV, zV⟩ := C.exists_near_trivial (triv.mono s)
  have tWu (k) := bounded_mul (tW k) (tu k).bounded
  have a₁ (k) := LivesOn.negligible (fun _ => hc.mul_right (cls (u k))) (.const _) ((bw k).sub (bounded_mul (tW k) b)) <|
    ((nW k D b).union (.of_eq_zero (S := fun j => {p | D j p = 0}) (by simp +contextual))).mono fun j p hp => or_iff_not_imp_right.2 (mem j p hp)
  have all := NegligibleOn.sum_finset (R := Nat.cast) (s := fun _ : ℕ => Finset.univ) (S := C.union) (u := fun j k p => w k p * u k p - W k j p * u k p) (.const _) <| by
    choose ε hε pos l using fun k => (nW k _ (tu k).bounded).exists_pos
    exact ⟨_, (Negligible.sum (s := .univ) fun k _ => hε k).comp Sigma.fst, fun x p hp => (l x.2 x.1 p hp).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => (pos k x.1).le) x.2.2) (majorant_pos p).le)⟩
  have a₂ := LivesOn.negligible (fun j => hc.mul_cls (D j)) ((Bounded.const c).mul b.cls) ((BoundedTame.sum (s := .univ) fun k _ => tWu k).sub tV) <|
    ((nV.sub all).mono fun j p hp => mem j p hp.1 hp.2).congr fun j p _ => by simp
  refine ((Negligible.sum (s := .univ) fun k _ => a₁ k).add a₂).congr fun j => ?_
  rw [cls_sub (.sum fun k _ => (tWu k).tame j) (tV.tame j), mul_sub, zV hc (b.tame j) (mem j), sub_zero, cls_sum fun k _ => (tWu k).tame j, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cls_sub ((bw k).tame j) ((bounded_mul (tW k) b).tame j), C.mul_cls_eq hc (b.tame j) (mem j) ((tW k).tame j) (tu k) ((tWu k).tame j)
    fun a ha => ⟨w k a, 0, zero_mem _, fun p hp => by simp [eW k j a ha p hp]⟩]
  ring

theorem prod_eq_zero (hc : LivesOn c Z) (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ S) {u v : K → P → ℝ} (tu : ∀ k, Tame (u k)) (triv : ∀ k, Trivial g S (v k))
    (cover : ∀ p ∈ S, ∃ k, u k p = v k p) : c * cls D * ∏ k, cls (u k) = 0 := by
  have := σ.sum_eq_zero_of_cells (K := Unit) hE h0 hD (fun _ => (Supported.self hE h0).mul 1) (fun _ => hc.mul_right (∏ k, cls (u k))) sub
  simp only [Fintype.sum_unique, one_mul, mul_right_comm c (∏ k, cls (u k))] at this
  refine this fun S' s C D b _ mem => ?_
  choose V tV nV zV using fun k => C.exists_near_trivial ((triv k).mono s)
  refine (LivesOn.negligible_prod (S := fun k j => {p ∈ C.union j | u k p = v k p}) (fun j => hc.mul_cls (D j)) ((Bounded.const c).mul b.cls)
    (fun k => (tu k).bounded.sub (tV k)) (fun k => ((nV k).mono fun j => sep_subset _ _).congr fun j p hp => by rw [hp.2]) fun j p hp => ?_).congr
    fun j => mul_prod_congr fun k _ => ?_
  · obtain ⟨a, ha, m⟩ := mem j p hp.1 hp.2
    exact (cover p (s m.1)).imp fun k e => ⟨⟨a, ha, m⟩, e⟩
  · rw [cls_sub (tu k) ((tV k).tame j), mul_sub, zV k hc (b.tame j) (mem j), sub_zero]

theorem slope (hc : LivesOn c Z) (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ S) {w u x : P → ℝ} (hw : Supported E fun p => w p * E p) (lip : Lip g S w)
    (tu : Tame u) (tx : Tame x) (triv : Trivial g S fun p => u p - w p * x p) : c * cls D * cls u = c * cls (fun p => w p * D p) * cls x := by
  have := σ.sum_eq_zero hE h0 hD hc sub (w := ![fun _ => 1, w]) (u := ![u, fun p => -x p]) (Fin.forall_fin_two.2 ⟨(Supported.self hE h0).mul 1, hw⟩)
    (Fin.forall_fin_two.2 ⟨.const 1, lip⟩) (Fin.forall_fin_two.2 ⟨tu, tx.neg⟩) (triv.congr fun p _ => by simp [sub_eq_add_neg])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, cls_neg] at this
  linear_combination this

theorem mul_eq_zero (hc : LivesOn c Z) (sub : ∀ p ∈ Z, D p ≠ 0 → p ∈ S) {u : P → ℝ} (triv : Trivial g S u) : c * cls D * cls u = 0 := by
  by_cases tu : Tame u
  · simpa using σ.prod_eq_zero (K := Unit) hE h0 hD hc sub (fun _ => tu) (fun _ => triv) (by simp)
  · rw [cls_of_not_tame tu, mul_zero]

theorem sum_eq_zero_of_avoid {w u : K → P → ℝ} (hw : ∀ k, Supported E fun p => w k p * E p) (lip : ∀ k, Lip g S (w k)) (tu : ∀ k, Tame (u k))
    (sub : ∀ k p, E p ≠ 0 → u k p ≠ 0 → p ∈ S) (zero : ∀ p, E p ≠ 0 → ∑ k, w k p * u k p = 0) : ∑ k, cls (u k) * cls (fun p => w k p * D p) = 0 := by
  refine sum_eq_zero_of_deep hE h0 hw hD fun J hJ D hD deep => ?_
  choose M hM using fun k => (tu k).exists_size
  let v (k p) := clip (M k * J * E p) (u k p)
  have pos (k p) : 0 ≤ M k * J * E p := mul_nonneg (mul_nonneg (hM k).nonneg hJ) (h0 p)
  have sv (k) : Supported E (v k) := ⟨(hE.mul _).clip (tu k), _, fun p => abs_clip_le (pos k p)⟩
  have e (k p) (z : D p ≠ 0) : v k p = u k p := clamp_eq_self_of_abs_le <| (hM k p).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (deep p z).2 (hM k).nonneg
  have move (k) : cls (u k) * cls (fun p => w k p * D p) = cls D * cls fun p => w k p * v k p := by
    have := σ.slope hE h0 (sv k) (.univ 1) (fun p _ z => sub k p (mt (sv k).eq_zero z) (abs_pos.1 ((abs_pos.2 z).trans_le (abs_clamp_le_abs (pos k p)))))
      (hw k) (lip k) (hD.label hE h0 (hw k)).tame hD.tame (.of_zero fun _ _ => sub_self _)
    linear_combination this - cls_mul_congr (D := fun p => w k p * D p) (sv k).tame (tu k) fun p z => e k p (right_ne_zero_of_mul z)
  simp only [move]
  rw [← Finset.mul_sum, ← cls_sum fun k _ => ((sv k).label hE h0 (hw k)).tame]
  exact cls_mul_cls_eq_zero fun p => or_iff_not_imp_left.2 fun z => by simpa only [e _ p z] using zero p (mt hD.eq_zero z)

end Separation
end Grand.Label
