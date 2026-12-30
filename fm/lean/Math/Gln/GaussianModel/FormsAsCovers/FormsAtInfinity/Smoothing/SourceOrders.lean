import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.NewtonSeriesTerms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.Main
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix

variable {n : ℕ} {κ : Type} {ht : Point n → ℝ} {d j l : ℤ} {V W : κ → Forms n} {B : FormOperator n} {x : Point n}

inductive In (ht : Point n → ℝ) (l : ℤ) : (κ → Forms n) → Prop
  | of {B : FormOperator n} {V : κ → Forms n} : Deg (-l) B → V ∈ tame ht κ → In ht l (B • V)
  | zero : In ht l 0
  | add {V W : κ → Forms n} : In ht l V → In ht l W → In ht l (V + W)

lemma In.op (v : In ht l V) (b : Deg d B) (h : j + d ≤ l := by omega) : In ht j (B • V) := by
  induction v with
  | of a t => rw [← mul_smul]; exact .of (b.mul a) t
  | zero => rw [smul_zero]; exact .zero
  | add _ _ p q => rw [smul_add]; exact p.add q

def cov (i : Option (Fin n)) : Period n → Coef n := i.elim (kept true) fun i => coframe (.inl i)

def vec (i : Option (Fin n)) : Period n → Coef n := i.elim (mate true) fun i a => dualFrame (.inl i) a - βC i * mate true a

lemma cov_some (i : Fin n) : (cov (some i) · x) = Sum.elim (Pi.single i 1) 0 := by ext (_ | _) <;> simp [cov, coframe_inl, Pi.single_apply]

inductive Many (ht : Point n → ℝ) : ℤ → (κ → Forms n) → Prop
  | base {j : ℤ} {V : κ → Forms n} : j ≤ 0 → V ∈ tame ht κ → Many ht j V
  | step {j l : ℤ} {V : κ → Forms n} (e : Bool) (i : Option (Fin n)) : Many ht j V → l ≤ j + 1 → Many ht l (wedgeOp e (cov i) • V)
  | zero {j : ℤ} : Many ht j 0
  | add {j : ℤ} {V W : κ → Forms n} : Many ht j V → Many ht j W → Many ht j (V + W)

lemma deg_cov (e) (i : Option (Fin n)) : Deg (-1) (wedgeOp e (cov i)) := by
  refine ActsWithDegree.cl (o := true) ?_ e
  rcases i with _ | i
  · exact (wedge_beta.add Cov.nu.dg).congr fun _ _ => by ext (_ | _) <;> simp [cov, kept, piC]
  · exact (SmoothAwayFromZero.actsWithDegree_clifford_wedge fun _ _ => contDiffAt_const).congr fun _ _ => cov_some i

lemma Many.order (m : Many ht j V) : In ht j V := by
  induction m with
  | base _ t => exact .of Deg.one.mono t
  | step e i _ _ h => exact h.op (deg_cov e i)
  | zero => exact .zero
  | add _ _ p q => exact p.add q

theorem many (t : V ∈ tame ht κ) (g : ∀ i x (s : Finset _), s.card < d → V i x s = 0) (h : j ≤ d + 2 - 2 * n) : Many ht j V := by
  let u (q : Bool × Option (Fin n)) := wedgeOp q.1 (cov q.2)
  let v (q : Bool × Option (Fin n)) := contractOp q.1 (vec q.2)
  have mem (q) : v q ∈ ops n := by
    have m := contractOp_timesG_mem q.1 (dualP_mem_invariants (n := n))
    obtain ⟨e, _ | i⟩ := q; exact m
    convert sub_mem (IsGen.contract e (.inl i)).mem (mul_mem (βC_mem i e) m) using 1
    exact FormOperator.ext fun W x _ => by simp [v, contractOp_apply, vec, mate, sub_smul, mul_smul, smul_sum, -Fintype.sum_sum_type]
  have dual (q r) : ac (u q) (v r) = if q = r then 1 else 0 := by
    obtain ⟨e, i⟩ := q; obtain ⟨f, k⟩ := r
    refine (ac_clOp true false e f (cov i) (vec k) (if i = k then 1 else 0) fun _ x m => ?_).trans (by by_cases h : i = k <;> simp [h])
    have s (k : Fin n) : (vec (some k) · x) = Sum.elim (Pi.single k 1) 0 - beta x k • (mate true · x) := by
      ext (_ | _) <;> simp [vec, dualFrame_inl, Pi.single_apply, beta_apply]
    have a : cov (n := n) none = kept true ∧ vec (n := n) none = mate true := ⟨rfl, rfl⟩
    cases i <;> cases k <;> simp [s, a, cov_some, kept_true, mate_true, pi_tau m, Pi.single_apply, eq_comm]
  have (F : Finset (Bool × Option (Fin n))) : ∀ (j d : ℤ) (A : FormOperator n) (V : κ → Forms n), A ∈ ops n → (∀ q ∈ F, ∃ s : ℂ, A * u q = s • (u q * A)) →
      V ∈ tame ht κ → (∀ i x (s : Finset _), s.card < d → V i x s = 0) → j ≤ d + F.card - 4 * n → Many ht j (A • V) := by
    induction F using Finset.induction with
    | empty =>
      intro j d A V a _ t g h
      by_cases o : j ≤ 0; exact .base o (tame_op t a)
      obtain rfl : V = 0 := funext fun i => Forms.ext fun x _ => funext fun s => g i x s (by have := s.card_le_univ; simp at this h; omega)
      rw [smul_zero]; exact .zero
    | insert q F m p =>
      intro j d A V a c t g h
      rw [card_insert_of_notMem m] at h
      obtain ⟨s, e⟩ := c q (mem_insert_self ..)
      have c (z : ℂ) (r) (o : r ∈ F) : ∃ s : ℂ, z • (A * v q) * u r = s • (u r * z • (A * v q)) := by
        obtain ⟨s, e⟩ := c r (mem_insert_of_mem o)
        refine ⟨-s, ?_⟩
        rw [smul_mul_assoc, mul_assoc, eq_neg_of_add_eq_zero_right ((dual r q).trans (ite_eq_right (ne_of_mem_of_not_mem o m))), mul_neg, ← mul_assoc, e]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; module
      have a (z : ℂ) := Subalgebra.smul_mem _ (mul_mem a (mem q)) z
      convert (Many.step (l := j) q.1 q.2 (p (j - 1) d _ V (a s) (c s) t g (by omega)) (by omega)).add
        (p j (d + 1) _ (u q • V) (a 1) (c 1) (tame_op t (deg_cov ..).mem) (fun i x s o => ?_) (by omega)) using 1
      · rw [← mul_smul, ← mul_smul, ← add_smul, one_smul, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← e, mul_assoc, mul_assoc, ← mul_add, ← ac, dual]
        simp
      change wedgeOp _ _ _ x s = 0
      rw [wedgeOp_apply, Finset.sum_apply]
      refine sum_eq_zero fun b _ => ?_
      by_cases y : idx q.1 b ∈ s
      · simp [ExteriorFockSpace.wedge_apply, g i x (s.erase _) (by have := card_erase_lt_of_mem y; omega : (#(s.erase (idx q.1 b)) : ℤ) < d)]
      · simp [ExteriorFockSpace.wedge_apply, y]
  exact this univ j d 1 V (one_mem _) (fun _ _ => ⟨1, by simp⟩) t g (by simp; omega)

theorem Many.leaf (m : Many ht j V) (l : ∀ i e, eulerOp e (V i) = 0) : In ht (2 + 2 * j) ((keep (true, false) * keep (true, true) : FormOperator n) • V) := by
  let P (e : Bool) : FormOperator n := keep (false, e) * partner (false, e)
  have swap (e e' : Bool) (h g : Period n → Coef n) (c : Coef n) (s : ∀ x ∈ dom n, (h · x) ⬝ᵥ (kept false · x) = c x)
      (r : wedgeOp e' g = wedgeOp e' h - if e = e' then mul (c.bar e) * partner (false, e) else 0) : SemiconjBy (P e) (wedgeOp e' h) (wedgeOp e' g) := by
    have a : ac (wedgeOp e' h) (keep (false, e)) = if e = e' then mul (c.bar e) else 0 := (ac_wedgeOp_contractOp ..).trans (by
      split_ifs with z; swap; rfl
      obtain rfl : e = e' := z
      exact mul_congr fun x m => by rw [Coef.bar_apply, Coef.sum_apply]; exact congrArg _ (s x m))
    have b : ac (partner (false, e)) (wedgeOp e' h) = 0 := ac_wedgeOp ..
    have z (W : Forms n) : partner (false, e) (partner (false, e) W) = 0 := congr($(sq_of_ac (ac_wedgeOp e e (mate false) _)) W)
    refine LinearMap.ext fun W => ?_
    simp only [P, Module.End.mul_apply, ac_apply b, LinearMap.zero_apply, zero_sub, map_neg, ac_apply ((ac_comm ..).trans a), r]
    split_ifs <;> simp [ac_apply (ac_partner (false, e) (false, e)), z]
  let Θ : FormOperator n := keep (true, false) * keep (true, true) * (P false * P true)
  have dy (e : Bool) : Deg (-1) (keep (true, e) : FormOperator n) := deg_cov e none
  have anti (e e' h) : SemiconjBy (keep (true, e) : FormOperator n) (wedgeOp e' h) (-wedgeOp e' h) :=
    (eq_neg_of_add_eq_zero_left (ac_wedgeOp ..)).trans (neg_mul ..).symm
  have pass (e h) : SemiconjBy (keep (true, false) * keep (true, true) : FormOperator n) (wedgeOp e h) (wedgeOp e h) := by
    simpa using (anti false e h).neg_right.mul_left (anti true e h)
  suffices In ht (2 + 2 * j) (Θ • V) by
    convert this using 1; ext1 i
    have (e : Bool) : P e (V i) = V i := (ac_apply (ac_partner (false, e) (false, e)) _).trans (by simp [show keep (false, e) _ = 0 from l i e])
    simp [Θ, this]
  clear l
  induction m with
  | base _ t =>
    have (e : Bool) : P e ∈ ops n := mul_mem (contractOp_mem e (Sum.elim pC (-βC)) (·.rec (fun i => (isBase_pCoord i).mem) fun i => neg_mem (βC_mem i)) (by
      rintro x m (_ | _) <;> simp [kept, eulerC, dualFrame_inl] <;> simp [dualFrame, sum_βC_mul m])) (wedgeOp_inl_mem e dualP_mem_invariants)
    rw [mul_smul (keep (true, false) * keep (true, true) : FormOperator n)]
    exact In.of ((dy false).mul (dy true)) (tame_op t (mul_mem (this false) (this true)))
  | zero => rw [smul_zero]; exact .zero
  | add _ _ p q => rw [smul_add]; exact p.add q
  | step e i _ _ h =>
    have same (f : Bool) {h} (s : ∀ x ∈ dom n, (h · x) ⬝ᵥ (kept false · x) = (0 : Coef n) x) := swap f e h h 0 s (by simp [mul_bar_zero])
    rw [← mul_smul]
    rcases i with _ | i
    · have (f : Bool) := same f (h := kept true) fun x _ => by
        rw [kept_true, kept_false]; simp [dotProduct_comm _ x.2.2, dotProduct_mulVec, beta]
      have z (e : Bool) : wedgeOp e (kept true) * (keep (true, e) : FormOperator n) = 0 := wedgeOp_sq ..
      have z : wedgeOp e (kept true) * (keep (true, false) * keep (true, true) : FormOperator n) = 0 := by
        cases e; rw [← mul_assoc, z, zero_mul]; rw [← (pass ..).eq, mul_assoc]; exact mul_eq_zero_of_right _ (z true)
      rw [show Θ * wedgeOp e (cov none) = _ from (pass ..).mul_left ((this false).mul_left (this true)), ← mul_assoc, z]; exact .zero
    let g : Period n → Coef n := Sum.elim (fun b => ((smoothAwayFromZero_wV (some i)).at b).coef) 0
    have eq (x : Point n) : (g · x) = Sum.elim (wV (some i) x.2.1) 0 := by ext (_ | _) <;> rfl
    have s (x : Point n) (_ : x ∈ dom n) : (cov (some i) · x) ⬝ᵥ (kept false · x) = pC i x := by rw [cov_some, kept_false]; simp
    have a := swap e e _ g _ s (FormOperator.ext fun W x _ => by
      rw [ite_eq_left rfl]; change clOp true e _ W x = clOp true e _ W x - tw e _ • clOp true e (mate false) W x
      rw [eq_sub_iff_add_eq]; simp only [clOp_apply, ← clAt_smul, ← clAt_add, eq, cov_some, mate_false]
      congr 1; ext (_ | _) <;> simp [wV, tauCovector_eq_tau])
    have b : SemiconjBy (P false * P true) (wedgeOp e (cov (some i))) (wedgeOp e g) := by
      cases e
      · exact a.mul_left (swap true false _ _ _ s (by simp))
      · exact (same false fun x m => by rw [eq, kept_false]; simp [w_dot m.1]).mul_left a
    rw [show Θ * _ = _ from (pass ..).mul_left b, mul_smul]
    exact h.op (d := -2) (ActsWithDegree.cl (o := true) ((actsWithDegree_clifford_wV (some i)).congr (k := -2) (fun x _ => eq x) (by simp [wt])) e)

def part (d : ℤ) : FormOperator n := cliff (.pi fun s => (if s.card = d then 1 else 0 : ℂ) • .proj s)

lemma part_apply (U : Forms n) (s) : part d U x s = if s.card = d then U x s else 0 := by simp [part]; split_ifs <;> simp

lemma part_mem : part d ∈ ops n := by
  let N : FormOperator n := ∑ e, ∑ b, wedgeOp e (coframe b) * contractOp e (dualFrame b)
  have mem : N ∈ ops n := sum_mem fun e _ => sum_mem fun b _ => mul_mem (IsGen.wedge e b).mem (IsGen.contract e b).mem
  have eq (U : Forms n) {x} (m : x ∈ dom n) (s) : N U x s = s.card * U x s := by
    have r (a c : Period n) : ∑ b, coframe b a x * dualFrame b c x = if a = c then 1 else 0 := by
      rcases a with a | a <;> rcases c with c | c <;> simp [coframe_inl, dualFrame_inl] <;> simp [coframe, dualFrame, sum_inv_mul m]
    have (e : Bool) : ∑ b, wedgeOp e (coframe b) (contractOp e (dualFrame b) U) x = ∑ a, wedge (idx e a) (contract (idx e a) (U x)) := by
      simp only [wedgeOp_apply, contractOp_apply, map_sum, map_smul, smul_sum, smul_smul, ← map_mul]
      rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]; simp only [← sum_smul, ← map_sum, r]; simp [-Fintype.sum_sum_type]
    have w (a : Idx n) : wedge a (contract a (U x)) s = if a ∈ s then U x s else 0 := by
      have := congr($(ExteriorFockSpace.contract_wedge a a (U x)) s)
      by_cases h : a ∈ s; simpa [ExteriorFockSpace.contract_apply, h] using this; simp [ExteriorFockSpace.wedge_apply, h]
    simp only [N, LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply, this, Finset.sum_apply, w]
    rw [Fintype.sum_bool]
    have : ∑ a : Idx n, (if a ∈ s then U x s else 0) = s.card * U x s := by simp [-Fintype.sum_sum_type]
    rw [← this, Fintype.sum_sum_type (α₁ := Period n), add_comm]; rfl
  have (p : Polynomial ℂ) : ∃ B ∈ ops n, ∀ U, ∀ x ∈ dom n, ∀ s, B U x s = p.eval (s.card : ℂ) * U x s := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨_, algebraMap_mem _ a, by simp⟩
    | add _ _ p q => obtain ⟨_, a, p⟩ := p; obtain ⟨_, b, q⟩ := q; exact ⟨_, add_mem a b, fun U x m s => by simp [p U x m, q U x m, add_mul]⟩
    | monomial _ _ p => obtain ⟨_, a, p⟩ := p; exact ⟨_, mul_mem a mem, fun U x m s => by rw [Module.End.mul_apply, p _ x m, eq U m]; simp; ring⟩
  obtain ⟨B, b, e⟩ := this (Lagrange.interpolate (Iic (Fintype.card (Idx n))) (fun i : ℕ => (i : ℂ)) fun i => if i = d then 1 else 0)
  convert b; refine FormOperator.ext fun U x m => funext fun s => ?_
  rw [e U x m, Lagrange.eval_interpolate_at_node _ Nat.cast_injective.injOn (mem_Iic.2 s.card_le_univ), part_apply]; simp

lemma wirtinger_part_apply (m : x ∈ dom n) (U : Forms n) (e v s) : wirtingerDeriv e (part d U) x v s = if s.card = d then wirtingerDeriv e U x v s else 0 := by
  rw [← constV_apply v x, ← wd_apply m, ← wd_apply m, ← part_apply]; rw [← Module.End.mul_apply, part, wd_cliff, Module.End.mul_apply]

lemma part_clAt (U : Forms n) (o e v s) :
    clAt o e (part (d + if o then -1 else 1) U x) v s = if s.card = d then clAt o e (U x) v s else 0 := by
  have (a : Period n) : cl o e a (part (d + if o then -1 else 1) U x) s = if s.card = d then cl o e a (U x) s else 0 := by
    by_cases m : idx e a ∈ s <;> cases o <;> simp [cl, ExteriorFockSpace.wedge_apply, ExteriorFockSpace.contract_apply, part_apply, m]
    exact if_congr (by have := card_pos.2 ⟨_, m⟩; omega) rfl rfl
  simp only [clAt, Finset.sum_apply, Pi.smul_apply, this]; split_ifs <;> simp

open Capelli (weyl) in
lemma of_mem_orderOneOperators {e} (y : B ∈ (weyl (n := n) e).orderOneOperators) (d) : ∃ w, Deg (-w) B ∧ part d * B = B * part (d + 1 - w) := by
  have key {U : Type} [AddCommGroup U] [Module ℂ U] (L : Act n U) (w : ℤ) (A : Fin n → FormOperator n) (F : Point n → (Fin n → ℂ) → U)
      (g : ∀ i, ActsWithDegree L (-w) fun x => F x (wV (some i) x.2.1 ᵥ* gm x)) (lin : ∀ x (a b : ℂ) u v, F x (a • u + b • v) = a • F x u + b • F x v)
      (r : ∀ i W, ∀ x ∈ dom n, A i W x = L.run e W x (F x (x.1 i)))
      (p : ∀ W, ∀ x ∈ dom n, ∀ v s, L.run e (part (d + 1 - w) W) x v s = if s.card = d then L.run e W x v s else 0) (a b) :
      ∃ w, Deg (-w) ((weyl e).cross A a b) ∧ part d * (weyl e).cross A a b = (weyl e).cross A a b * part (d + 1 - w) := by
    have eq (W : Forms n) (x) (m : x ∈ dom n) : (weyl e).cross A a b W x = L.run e W x
        (x.2.1 a • F x (wV (some b) x.2.1 ᵥ* gm x) + (-x.2.1 b) • F x (wV (some a) x.2.1 ᵥ* gm x)) := by
      rw [← lin, show x.2.1 a • wV (some b) x.2.1 ᵥ* gm x + _ = x.2.1 a • x.1 b + (-x.2.1 b) • x.1 a by
        ext; simp [wV, sub_vecMul, smul_vecMul, gm]; ring, lin, L.add, L.smul, L.smul, ← r _ W x m, ← r _ W x m, map_neg, neg_smul]; rfl
    exact ⟨w, (((g b).smul (w := -w) (actsWithDegree_times_of_mem_steady (steady_base (isBase_pCoord a)))).add
      ((g a).smul (actsWithDegree_times_of_mem_steady (neg_mem (steady_base (isBase_pCoord b)))))).deg e eq,
      FormOperator.ext fun W x m => funext fun s => by simp only [Module.End.mul_apply, part_apply, eq _ x m, p W x m]⟩
  rcases y with ⟨a, b, rfl | rfl⟩ | ⟨a, b, rfl | rfl⟩
  · refine key derives 1 _ (fun x c => mk (vecMulVec x.2.1 c) 0 0) (fun i => actsWithDegree_derives_vecMulVec none (some i))
      (fun _ _ _ _ _ => by apply point_ext₂ <;> simp [vecMulVec_add]) (fun i W x m => ?_) (fun W x m v s => by simpa [derives] using wirtinger_part_apply m W e v s) a b
    simp only [Capelli.Weyl.dw, Capelli.Weyl.T, Capelli.Weyl.bos, Capelli.Weyl.p, weyl, LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply,
      Newton.mul_apply, Coef.bar_apply, wd_apply m, ← wirtinger_smul_right, ← wirtinger_sum_right, derives]
    congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Capelli.unit, Capelli.coord, mk, vecMulVec_apply, ite_and]
  · refine key derives 1 _ (fun _ c => mk 0 0 c) (fun i => actsWithDegree_derives_wV_vecMul (some i)) (fun _ _ _ _ _ => by apply point_ext₂ <;> simp)
      (fun i W x m => ?_) (fun W x m v s => by simpa [derives] using wirtinger_part_apply m W e v s) a b
    rw [Capelli.weyl_dσ, wd_apply m]; refine congrArg _ ?_; ext <;> simp [frameAt, Capelli.unit, mk]
  · have f (x : Point n) (m : x ∈ dom n) (c) : c ᵥ* gm x ᵥ* (gm x)⁻¹ = c := by simp [gm_inv m]
    refine key (cliffordAction true) 2 _ (fun x c => Sum.elim (c ᵥ* (gm x)⁻¹) 0) (fun i => (actsWithDegree_clifford_wV (some i)).congr (fun x m => by rw [f x m]) le_rfl)
      (fun _ _ _ _ _ => by ext (_ | _) <;> simp [add_vecMul, smul_vecMul]) (fun i W x m => ?_)
      (fun W x _ v s => add_sub_assoc d 1 2 ▸ part_clAt W true e v s) a b
    rw [show x.1 i = Pi.single i 1 ᵥ* gm x by simp; rfl, f x m]; simp [cliffordAction, clAt, Pi.single_apply]; rfl
  · refine key (cliffordAction false) 0 _ (fun _ c => Sum.elim (0 : Fin n → ℂ) c) (fun i => actsWithDegree_clifford_wV_vecMul (some i))
      (fun _ _ _ _ _ => by ext (_ | _) <;> simp) (fun i W x m => ?_) (fun W x _ v s => by rw [sub_zero]; exact part_clAt W false e v s) a b
    simp [Capelli.weyl_ισ, contractOp_apply, cliffordAction, clAt, dualFrame, cl]

theorem source_order {k : ℕ} {ht : Point (k + 2) → ℝ} {W : κ → Forms (k + 2)} (t : W ∈ tame ht κ) (s : ∀ i, Capelli.Slides (W i))
    (g : ∀ i, IsDegree (2 * k + 2) (W i)) : In ht 2 ((d₁ : FormOperator (k + 2)) • W) ∧ In ht 2 ((d₂ : FormOperator (k + 2)) • W) := by
  have o (e : Bool) : (Capelli.weyl (n := k + 2) e).IsSource W := ⟨funext fun i => ((s i).isSource e).eu,
    funext fun i => ((s i).isSource e).dw, funext fun i => ((s i).isSource e).dσ, funext fun i => ((s i).isSource e).ισ⟩
  have w (e : Bool) := (Capelli.within_ops e).mono (show ops (k + 2) ≤ Capelli.keeper _ (tame ht κ) from fun _ b _ w => tame_op w b)
  have key {e V} (m : V ∈ Capelli.order (Capelli.weyl (n := k + 2) e).orderOneOperators (tame ht κ) 1) : In ht 2 ((part (2 * k + 3) : FormOperator (k + 2)) • V) := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨B, y, V, t, rfl⟩ := m; obtain ⟨w, b, e⟩ := of_mem_orderOneOperators y (2 * k + 3)
      rw [← mul_smul, e, mul_smul]
      exact (many (j := 2 - w) (d := 2 * k + 3 + 1 - w) (tame_op t part_mem) (fun i x s h => (part_apply ..).trans (ite_eq_right h.ne)) (by omega)).order.op b
    | zero => rw [smul_zero]; exact .zero
    | add _ _ _ _ p q => rw [smul_add]; exact p.add q
    | smul c _ _ p => rw [smul_comm]; exact p.op (.const c)
  have same {V : κ → Forms (k + 2)} (g : ∀ i, IsDegree (2 * k + 2 + 1) (V i)) : V = (part (2 * k + 3) : FormOperator (k + 2)) • V :=
    funext fun i => Forms.ext fun x _ => funext fun s => .trans (by split_ifs; exacts [rfl, g i x s (by omega)]) (part_apply ..).symm
  have a (e : Bool) := key ((o e).del_mem (w e) t); have b (e : Bool) := key ((o e).theta_mem (w e) t)
  simp only [Capelli.weyl_del, Capelli.weyl_theta] at a b
  rw [same (V := (d₁ : FormOperator (k + 2)) • W) fun i => (g i).d₁, same (V := (d₂ : FormOperator (k + 2)) • W) fun i => (g i).d₂, d₁, d₂, add_smul, sub_smul, smul_add, smul_sub,
    sub_eq_add_neg]
  exact ⟨(a _).add (b _), (a _).add ((b _).op Deg.one.neg)⟩

end FormsAsCovers.Infinity.Tail
