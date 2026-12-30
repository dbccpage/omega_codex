import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CoefficientBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Main

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Capelli (extend leafForms Mat Weights HasCharacter NonResonant)

variable {n m : ℕ} {x : Point n} (e : Bool) {A B : FormOperator n} {U : Forms n} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ}

theorem del_diag (b : B ∈ fam n) (U) : del e (diag B U) = diag (del e * B) U := Forms.ext fun x hx => by
  have this (a) : wirtingerDeriv false detAt x (dir a) = _ := wirtinger_det_dir false hx a
  rw [diag_apply (mul_mem (diffOps_fam (ops_le (del_mem e))) b)]
  simp [del_eq, differential_apply₂ _ _ _ hx, wirtinger_diag e b U hx, this]

theorem theta_diag (b : B ∈ fam n) (U) : theta e (diag B U) = diag (theta e * B) U + wedgeDy e (diag B (vary e U)) := Forms.ext fun x hx => by
  have this (a) : wirtingerDeriv false detAt x (slide x a) = _ := wirtinger_det_slide false hx a
  rw [Forms.add_apply, diag_apply (mul_mem (diffOps_fam (ops_le (theta_mem e))) b)]
  simp [theta_eq, differential_apply₂ _ _ _ hx, wirtinger_diag e b U hx, this, detDyCoef, hx.2, wedgeDy, wedgeOp_apply, sum_add_distrib, -Fintype.sum_sum_type]

theorem dyWedgeOperator_diag (b : B ∈ fam n) (U) : dyWedgeOperator e ((cond e d₁ d₂ : FormOperator n) (diag B U)) = dyWedgeOperator e (diag (cond e d₁ d₂ * B) U) := by
  have z (e) (V : Forms n) : dyWedgeOperator e (wedgeDy e V) = 0 := by rw [dyWedgeOperator_eq, ← Module.End.mul_apply, mul_assoc, wedgeDy, wedgeOp_sq]; simp
  have a {A} (a : A ∈ ops n) := diag_apply (mul_mem (diffOps_fam (ops_le a)) b)
  have : diag (cond e d₁ d₂ * B) U = diag (del (!e) * B) U + (cond e 1 (-1) : ℂ) • diag (theta e * B) U := Forms.ext fun x _ => by
    cases e <;> simp [a d₁_mem, a d₂_mem, a (del_mem _), a (theta_mem _)] <;> simp [d₁, d₂, sub_eq_add_neg]
  rw [this]
  cases e <;> simp [d₁, d₂, del_diag _ b, theta_diag _ b, z, sub_eq_add_neg]

theorem gen_diag (g : IsGen A) : ∃ e, ∃ c : ℂ, ∀ B ∈ fam n, ∀ U, A (diag B U) = diag (A * B) U + c • diag B (vary e U) := by
  have a {B} (b : B ∈ fam n) := diag_apply (mul_mem (diffOps_fam (ops_le g.mem)) b)
  cases g with
  | der e ξ =>
    let G (t : ℂ) := detAt ((fun i j => if i = j then 1 else 0, 0) + t • ξ)
    have d : DifferentiableAt ℝ G 0 := by have := (contDiff_detAt (n := n)).differentiable (by simp); fun_prop
    refine ⟨e, tw e (wirtingerDeriv false G 0 1), fun B b U => Forms.ext fun x hx => ?_⟩
    have : wirtingerDeriv false detAt x (frameAt x ξ) = detAt x * wirtingerDeriv false G 0 1 :=
      (wirtinger_eq_of_eq_on_line (contDiff_detAt.differentiable (by simp) x) (d.fun_const_smul (detAt x)) (fun t => by
        simp only [G, zero_add, smul_eq_mul, mul_one, detAt]
        rw [mul_comm, ← Matrix.det_mul]; congr 1; ext; simp [frameAt, Matrix.mul_apply, add_mul, sum_add_distrib, mul_sum, mul_assoc]) false).trans
        (wirtinger_const_smul d _ false 1)
    rw [Forms.add_apply, a b]; simp [wd_apply hx, wirtinger_diag e b U hx, this, hx.2]
  | _ => exact ⟨false, 0, fun B b U => Forms.ext fun x _ => by
      rw [Forms.add_apply, a b]; simp [diag_apply b, wedgeOp_apply, contractOp_apply]⟩

theorem enough_diag (b : B ∈ ops n) : ∀ᶠ N in enough n, ∀ wt (T : ℕ → FormOperator n) (I : Set (Forms n)), (∀ j, T j ∈ fam n) →
    (∀ e, ∀ U ∈ I, vary e U ∈ I) → (∀ U ∈ I, ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
      ∀ B ∈ N, B ∈ under (fun a : ℕ × L => wt a.1) fun a => T a.1 (extend a.2 U)) → ∀ U ∈ I, B ∈ under wt fun j => diag (T j) U := by
  let P (B : FormOperator n) := ∀ A ∈ ops n, ∀ᶠ N in enough n, ∀ wt (T : ℕ → FormOperator n) (I : Set (Forms n)), (∀ j, T j ∈ fam n) →
    (∀ e, ∀ U ∈ I, vary e U ∈ I) → (∀ U ∈ I, ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
      ∀ B ∈ N, B ∈ under (fun a : ℕ × L => wt a.1) fun a => T a.1 (extend a.2 U)) → ∀ U ∈ I, B ∈ under wt fun j => diag (A * T j) U
  have one : P 1 := fun A a => (enough_mem a).mono fun N m wt T I t _ h U u M => by
    rcases le_or_gt M 0 with l | l
    · refine ⟨0, fun _ x hx s => absurd (s.trans l) (not_le.2 ?_)⟩
      have := norm_pos_iff.2 hx.2; unfold size; positivity
    obtain ⟨C, c⟩ := h U u _ ((isCompact_closedBall (0 : ℂ) M).diff (Metric.isOpen_ball (x := 0) (ε := M⁻¹)))
      (by rintro _ m rfl; exact m.2 (by simpa)) _ m M
    refine ⟨C, fun j x hx s => ?_⟩
    have p := norm_pos_iff.2 hx.2
    have : ‖detAt x‖ + ‖detAt x‖⁻¹ ≤ M := le_trans (sub_nonneg.1 (by unfold size; ring_nf; positivity)) s
    rw [Module.End.one_apply, diag_apply (mul_mem (diffOps_fam (ops_le a)) (t j))]
    exact c (j, ⟨detAt x, by simpa [inv_le_comm₀ l p] using ⟨by linarith [inv_pos.2 p], by linarith⟩⟩) x hx s
  suffices ∀ C, P C → P (C * B) by simpa only [one_mul] using this 1 one 1 (one_mem _)
  induction b using Algebra.adjoin_induction with
  | mem G g =>
    intro C c A a
    obtain ⟨e, z, k⟩ := gen_diag g
    filter_upwards [c A a, c _ (mul_mem (IsGen.mem g) a)] with N p q wt T I t v h U u M
    obtain ⟨D, d⟩ := Submodule.smul_mem _ z (p wt T I t v h _ (v e U u)) M
    obtain ⟨E, l⟩ := q wt T I t v h U u M
    exact ⟨E + D, fun j x hx s => by
      simpa [k _ (mul_mem (diffOps_fam (ops_le a)) (t j)), add_mul, mul_assoc] using norm_add_le_of_le (l j x hx s) (d j x hx s)⟩
  | algebraMap z =>
    exact fun C c A a => (c A a).mono fun N p wt T I t v h U u => by
      rw [← Algebra.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ z (p wt T I t v h U u)
  | add _ _ _ _ i j =>
    exact fun C c A a => ((i C c A a).and (j C c A a)).mono fun N p wt T I t v h U u => by
      rw [mul_add]; exact add_mem (p.1 wt T I t v h U u) (p.2 wt T I t v h U u)
  | mul _ _ _ _ i j => exact fun C c => mul_assoc C _ _ ▸ j _ (i C c)

theorem dyWedgeOperator_ops : dyWedgeOperator e ∈ ops n := dyWedgeOperator_eq (n := n) e ▸ mul_mem (isBase_detCoef.mem e) (dY_mem_ops e)

theorem input_vary (u : IsInput ht μ (2 * m) U) : IsInput ht μ (2 * m) (vary e U) :=
  have b := zero_add ((m, m) : ℤ × ℤ) ▸ good_basic (vary_good e) (basic_of_leaf u.leaf)
  ⟨⟨basic_leaf b, basic_degree b⟩, Capelli.eigen_special (vary_good e).1.1 u.eigen, u.within.imp fun _ => diffOps_within (ops_le (vary_ops e)) U,
    (u.bdd.op (ops_le (vary_ops e))).congr fun γ x _ => congrArg (· x) (LinearMap.congr_fun (right_ops γ (vary_ops e)) U)⟩

structure Fibrewise (N : Set (FormOperator n)) (ht : Mat n → ℝ) (f : Weights n) (V : ℕ → Forms n) : Prop where
  leaf (j) : V j ∈ leafForms n (2 * (n - 1))
  fixed (j γ) : Fixes γ f → right γ (V j) = V j
  graph (j) : ∀ b ≠ 0, V j - W f ∈ ideal n b 0
  bdd : ∀ B ∈ N, B ∈ under (fun _ => ht) V
  step : ∀ B ∈ N, B ∈ under (fun j g => scale j * ht g) fun j => V (j + 1) - V j
  closed (e : Bool) : ∀ B ∈ N, B ∈ under (fun j g => scale j * ht g) fun j => dyWedgeOperator e ((cond e d₁ d₂ : FormOperator n) (V j))

theorem under_mul {ι : Type} {wt : ι → Mat n → ℝ} {U : ι → Forms n} (h : A * B ∈ under wt U) : A ∈ under wt fun i => B (U i) := h

theorem under_add {ι : Type} {U : ι → Forms n} {V : ι → Forms n} (a : B ∈ under (fun _ => ht) U) (t : V ∈ tame (fun x : Point n => ht x.1) ι)
    (b : B ∈ ops n) : B ∈ under (fun _ => ht) fun i => U i + V i := fun M => by
  obtain ⟨C, c⟩ := a M; obtain ⟨D, d⟩ := t B b M
  exact ⟨C + D, fun i x hx s => by simpa [add_mul] using norm_add_le_of_le (c i x hx s) (d i x hx s)⟩

theorem IsNice.tame [NeZero n] {N d A f} {ι : Type} (a : IsNice d A) (m : IsModerate N ht) (b : BoundedBy ht f) :
    (fun _ : ι => A f) ∈ tame (fun x : Point n => ht x.1) ι := (a.within f).elim fun _ r => m.tame (fun _ => r) ((b.nice m a).reindex Prod.snd)

theorem exists_fibrewise (two : 2 ≤ n) (N : ℕ) {P : Set (FormOperator n) → Prop} (p : ∀ᶠ S in enough n, P S) : ∃ S k, P S ∧ S ⊆ ops n ∧
    ∀ {ht : Mat n → ℝ} {μ f}, IsModerate N ht → HasCharacter μ f → BoundedBy ht f → (∀ e, NonResonant (μ e) k) → ∃ V, Fibrewise S ht f V := by
  have : NeZero n := ⟨by omega⟩
  have fin {P : Set (FormOperator n) → Prop} (p : ∀ᶠ S in enough n, P S) : ∃ S, P S ∧ S.Finite ∧ S ⊆ ops n := by
    obtain ⟨s, f, h⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 p
    exact ⟨Subtype.val '' s, h (Set.mem_iInter₂.2 fun B m => ⟨B, m, rfl⟩), f.image _, by rintro _ ⟨B, -, rfl⟩; exact B.2⟩
  obtain ⟨S, p, f, s⟩ := fin p
  obtain ⟨R, q, g, r⟩ := fin (f.eventually_all.2 fun B b => (enough_diag (s b)).and
    (eventually_all.2 fun e => enough_diag (mul_mem (s b) (dyWedgeOperator_ops e))))
  obtain ⟨k, c⟩ := (g.eventually_all.2 fun B b => converges (r b) N 1).exists
  refine ⟨S, k + 2 * n ^ 2, p, s, fun {ht μ f} m ch l res => ?_⟩
  obtain ⟨η, ν, gr⟩ := Capelli.Q_graph W (nice n (2 * (n - 2))) (fun e i j _ a => IsNice.leftD e i j a) (fun e i j _ a => IsNice.leftF e i j a)
    (fun e i j => W_left e i j two) res
  obtain ⟨O, o⟩ : ∃ O : ℕ → FormOperator n, ∀ j, O j = (Z j + d₁ * d₂ * K 1) * Capelli.Q μ k := ⟨_, fun _ => rfl⟩
  have md (j) : Z j + d₁ * d₂ * K 1 ∈ made n := add_mem (Z_made j) (mul_mem d_one_mul_d_two_mem_generated (K_made 1))
  have fm (j) : O j ∈ fam n := o j ▸ mul_mem (made_fam (md j)) (diffOps_fam (ops_le (Capelli.Q_mem μ k)))
  have ap (j b U) : O j (extend b U) = Z j (seed μ k b U) + d₁ (d₂ (K 1 (seed μ k b U))) := by simp [o, seed]
  have dd : d₁ (d₂ (η f)) ∈ leafForms n (2 * (n - 1)) := by
    rw [show 2 * (n - 1) = 2 * (n - 2) + 1 + 1 by omega]
    exact ⟨made_isLeafForm (B := d₁ * d₂) d_one_mul_d_two_mem_generated (IsNice.leaf ν f).1, (IsDegree.d₂ (IsNice.leaf ν f).2).d₁⟩
  have i := isInput_W m ch l
  have q' {B} (b : B ∈ S) (e wt T t h) := (q B b).2 e wt T {U | IsInput ht μ (2 * (n - 1)) U} t (fun e _ => input_vary e) h (W f) i
  replace q {B} (b : B ∈ S) (wt T t h) := (q B b).1 wt T {U | IsInput ht μ (2 * (n - 1)) U} t (fun e _ => input_vary e) h (W f) i
  have grows {L : Set ℂ} {B : FormOperator n} {U : ℕ → L → Forms n} (h : Grows (fun x => ht x.1) (-(1 : ℕ)) fun j b => B (U j b)) :
      B ∈ under (fun (a : ℕ × L) g => scale a.1 * ht g) fun a => U a.1 a.2 := fun M =>
    (h M).imp fun C l a => by simpa [scale, mul_assoc] using l a.1 a.2
  refine ⟨fun j => diag (O j) (W f) + -d₁ (d₂ (η f)), fun j => add_mem ?_ (neg_mem dd), fun j γ z => ?_, fun j b z => mem_ideal z ?_,
    fun B b => under_add (q b _ O fm fun U u L a z B b => ?_) (neg_mem (tame_op (IsNice.tame ν m l) (mul_mem d₁_mem d₂_mem))) (s b), fun B b => ?_, fun e B b => ?_⟩
  · have v {b} (z : b ≠ 0) : O j (extend b (W f)) ∈ leafForms n (2 * (n - 1)) := by
      have a := i.seed_leaf k z
      have := good_basic (good_mul (l := 0) (good_mul d₁_good d₂_good rfl) (K_good 1)) (basic_of_leaf a)
      rw [zero_add] at this
      exact ap .. ▸ add_mem (Z_leaf a j) ⟨basic_leaf this, basic_degree this⟩
    replace v (x : Point n) : ∃ V ∈ leafForms n (2 * (n - 1)), ∀ y, detAt y = detAt x → diag (O j) (W f) y = V y := by
      by_cases z : detAt x = 0
      · exact ⟨0, zero_mem _, fun y e => Forms.apply_of_notMem _ fun m => m.2 (e.trans z)⟩
      · exact ⟨_, v z, fun y e => e ▸ diag_apply (fm j) _ y⟩
    choose V v e using v
    refine ⟨⟨fun c d u a b x s => ?_, fun x => ?_, fun x => ?_⟩, fun x => ?_⟩ <;> rw [e x x rfl]
    exacts [e x (rescale c d x) rfl ▸ (v x).1.invariant c d u a b x s, (v x).1.hol x, (v x).1.anti x, (v x).2 x]
  · have t := LinearMap.congr_fun (right_made γ d_one_mul_d_two_mem_generated) (η f)
    simp only [Module.End.mul_apply, z.right ν] at t
    rw [map_add, map_neg, t]
    refine congrArg (· + _) (Forms.ext fun x _ => ?_)
    have := LinearMap.congr_fun ((right_made γ (md j)).mul_right (right_seed γ μ k (detAt x))) (W f)
    simp only [Module.End.mul_apply, LinearMap.add_apply, z.right W_nice] at this
    rw [right_apply, diag_apply (fm j), diag_apply (fm j), detAt_right, ← right_apply, ap, this]
  · rintro x hx rfl y
    have g := gr f ch _ z
    have c := W_closed f z
    have := Z_fibre (W := seed μ k (detAt x) (W f)) (by simpa [seed] using add_mem (d₁_ideal g) c.1)
      (by simpa [seed, d₂_d₁_apply] using add_mem (d₂_ideal g) c.2) j
    rw [← value_of_mem (add_mem this g) y, value_eq, value_eq]
    congr 2; simp only [Forms.add_apply, Forms.sub_apply, Forms.neg_apply, diag_apply (fm j), ap, seed, Module.End.mul_apply]; abel
  · have y := IsInput.ready u m a z k
    simp only [ap]
    exact under_add (fun M => ((c B b m.isWeight _ y.d₁ y.d₂).bounded (r b) m.isWeight y.tame M).imp fun _ l a => l a.1 a.2)
      (fun B b M => (made_tame m.isWeight (mul_mem d_one_mul_d_two_mem_generated (K_made 1)) y.tame B b M).imp fun _ l a => l a.2) (r b)
  · convert q b (fun j g => scale j * ht g) (fun j => O (j + 1) - O j) (fun j => sub_mem (fm _) (fm _)) fun U u L a z B b => ?_ using 3 with j
    · exact Forms.ext fun x _ => by simp [diag_apply (fm _), diag_apply (sub_mem (fm _) (fm _))]
    have y := IsInput.ready u m a z k
    simpa only [LinearMap.sub_apply, ap, add_sub_add_right_eq_sub, SetLike.mem_coe] using grows (c B b m.isWeight _ y.d₁ y.d₂).step
  · have a {B} (b : B ∈ ops n) (j) := mul_mem (diffOps_fam (ops_le b)) (fm j)
    have d : cond e d₁ d₂ ∈ ops n := by cases e; exacts [d₂_mem, d₁_mem]
    have this (j) : dyWedgeOperator e ((cond e d₁ d₂ : FormOperator n) (diag (O j) (W f) + -d₁ (d₂ (η f)))) = dyWedgeOperator e (diag (cond e d₁ d₂ * O j) (W f)) := by
      rw [← dyWedgeOperator_diag e (fm j)]; cases e <;> simp [d₂_d₁_apply]
    simp only [this]
    refine under_mul (q' b e (fun j g => scale j * ht g) (fun j => cond e d₁ d₂ * O j) (a d) fun U u L a z B b => ?_)
    have y := IsInput.ready u m a z k
    replace c := c B b m.isWeight _ y.d₁ y.d₂
    cases e
    · simpa [ap, d₂_d₁_apply] using grows c.d₂
    · simpa [ap] using grows c.d₁

end FormsAsCovers.Infinity.Thom
