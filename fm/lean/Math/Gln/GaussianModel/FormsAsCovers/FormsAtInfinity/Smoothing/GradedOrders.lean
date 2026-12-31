import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.FrequencyClasses

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix
open scoped ContDiff

variable {n : ℕ} {x : Point n} {d k l w : ℤ} {A B r : FormOperator n}

def piC (k : Fin n) : Coef n := ∑ i, invEntryCoef k i * pC i

inductive Cov : ℤ → (Period n → Coef n) → Prop
  | perp (a : Fin n) : Cov 2 (Sum.elim (ellCoef a) 0)
  | along : Cov 1 (Sum.elim dualP 0)
  | nu : Cov 1 (Sum.elim 0 piC)

inductive Raise : ℤ → FormOperator n → Prop
  | flat (e : Bool) (v : Flat n) : Raise 1 (flatDeriv e v)
  | cov {w : ℤ} {h : Period n → Coef n} (e : Bool) : Cov w h → Raise w (wedgeOp e h)

inductive Fil : ℤ → FormOperator n → Prop
  | base {l : ℤ} {B : FormOperator n} : l ≤ 0 → B ∈ ops n → Fil l B
  | raise {w l k : ℤ} {r A : FormOperator n} : Raise w r → Fil l A → k ≤ l + w → Fil k (r * A)
  | zero {l : ℤ} : Fil l 0
  | add {l : ℤ} {A B : FormOperator n} : Fil l A → Fil l B → Fil l (A + B)

lemma Fil.mono (f : Fil l A) (h : k ≤ l := by omega) : Fil k A := by
  induction f with
  | base o b => exact .base (by omega) b
  | raise r f o => exact .raise r f (by omega)
  | zero => exact .zero
  | add _ _ a b => exact (a h).add (b h)

lemma Fil.mul (f : Fil l A) (b : B ∈ ops n) : Fil l (A * B) := by
  induction f with
  | base o a => exact .base o (mul_mem a b)
  | raise r _ o f => rw [mul_assoc]; exact .raise r f o
  | zero => exact .zero
  | add _ _ a b => exact a.add b

lemma Fil.smul (f : Fil l A) (c : ℂ) : Fil l (c • A) := by simpa using f.mul (Subalgebra.smul_mem _ (one_mem _) c)

def ad (e : Bool) (v : Flat n) (B : FormOperator n) : FormOperator n := flatDeriv e v * B - B * flatDeriv e v

inductive Nil : FormOperator n → Prop
  | zero : Nil 0
  | step {B : FormOperator n} : (∀ e v, Nil (ad e v B)) → Nil B

lemma Nil.add (a : Nil A) (b : Nil B) : Nil (A + B) := by
  induction a generalizing B with
  | zero => rwa [zero_add]
  | step a h =>
    rcases b with _ | b
    · rw [add_zero]; exact .step a
    · exact .step fun e v => by convert h e v (b e v) using 1; unfold ad; noncomm_ring

lemma Nil.mul (a : Nil A) (b : Nil B) : Nil (A * B) := by
  induction a generalizing B with
  | zero => exact .zero
  | step _ h => induction b with
    | zero => rw [mul_zero]; exact .zero
    | step b k => exact .step fun e v => by convert (h e v (.step b)).add (k e v) using 1; unfold ad; noncomm_ring

structure Deg (d : ℤ) (B : FormOperator n) : Prop where
  mem : B ∈ ops n
  nil : Nil B
  fil {l : ℤ} {A : FormOperator n} : Fil l A → Fil (l - d) (B * A)

namespace Deg

lemma zero : Deg d (0 : FormOperator n) := ⟨zero_mem _, .zero, fun _ => .zero⟩
lemma add (a : Deg d A) (b : Deg d B) : Deg d (A + B) := ⟨add_mem a.1 b.1, a.2.add b.2, fun f => (a.3 f).add (b.3 f)⟩
lemma mono (a : Deg d A) (h : d ≤ k := by omega) : Deg k A := ⟨a.1, a.2, fun f => (a.3 f).mono⟩

lemma mul (a : Deg d A) (b : Deg k B) (h : d + k ≤ w := by omega) : Deg w (A * B) :=
  ⟨mul_mem a.1 b.1, a.2.mul b.2, fun f => (a.3 (b.3 f)).mono⟩

lemma const (c : ℂ) : Deg 0 (c • 1 : FormOperator n) :=
  ⟨Subalgebra.smul_mem _ (one_mem _) c, .step fun _ _ => by simpa [ad] using Nil.zero, fun f => by simpa using f.smul c⟩

lemma one : Deg 0 (1 : FormOperator n) := by simpa using const 1
lemma smul (a : Deg d A) (c : ℂ) : Deg d (c • A) := by simpa using (const c).mul a (w := d)
lemma neg (a : Deg d A) : Deg d (-A) := by simpa using a.smul (-1)
lemma sub (a : Deg d A) (b : Deg d B) : Deg d (A - B) := sub_eq_add_neg A B ▸ a.add b.neg

lemma sum {κ} [Fintype κ] {B : κ → FormOperator n} (b : ∀ c, Deg d (B c)) : Deg d (∑ c, B c) :=
  sum_induction _ _ (fun _ _ => add) zero fun c _ => b c

lemma of (o : 0 ≤ d) (m : B ∈ ops n) (y : ∀ e v, Deg (d - 1) (ad e v B))
    (c : ∀ w h e, Cov w h → ∃ s : ℂ, Deg (d - w) (B * wedgeOp e h - s • (wedgeOp e h * B))) : Deg d B := by
  refine ⟨m, .step fun e v => (y e v).nil, fun f => ?_⟩
  induction f with
  | base _ b => exact .base (by omega) (mul_mem m b)
  | @raise w l k r A s f _ h =>
    obtain ⟨t, c⟩ : ∃ s : ℂ, Deg (d - w) (B * r - s • (r * B)) := by
      cases s with
      | flat e v => exact ⟨1, by simpa [ad] using (y e v).neg⟩
      | cov e k => exact c _ _ e k
    convert Fil.add (l := k - d) (c.fil f).mono ((Fil.raise s h (by omega)).smul t) using 1
    simp [sub_mul, mul_assoc]
  | zero => rw [mul_zero]; exact .zero
  | add _ _ a b => rw [mul_add]; exact a.add b

lemma raise (s : Raise w r) (m : r ∈ ops n) (c : ∀ e v, ad e v r = 0) : Deg (-w) r :=
  ⟨m, .step fun e v => c e v ▸ .zero, fun f => .raise s f (by omega)⟩

end Deg

structure Act (n : ℕ) (U : Type) [AddCommGroup U] [Module ℂ U] where
  run : Bool → Forms n → Point n → U → ExteriorFockSpace (Idx n)
  add : ∀ e W x u v, run e W x (u + v) = run e W x u + run e W x v
  smul : ∀ e W x (c : ℂ) u, run e W x (c • u) = tw e c • run e W x u

def times : Act n ℂ := ⟨fun e W x c => tw e c • W x, by simp [add_smul], by simp [mul_smul]⟩
def derives : Act n (Point n) := ⟨fun e W => wirtingerDeriv e W, fun e _ _ => wirtinger_add_right e, fun e _ _ => wirtinger_smul_right e⟩
def cliffordAction (o : Bool) : Act n (Flat n) := ⟨fun e W x => clAt o e (W x), fun _ _ _ => clAt_add _ _ _, fun _ _ _ => clAt_smul _ _ _⟩

variable {U : Type} [AddCommGroup U] [Module ℂ U] {L : Act n U} {F G : Point n → U} {c : Point n → ℂ}

def ActsWithDegree (L : Act n U) (d : ℤ) (F : Point n → U) : Prop := ∀ e, ∃ B, Deg d B ∧ ∀ W, ∀ x ∈ dom n, B W x = L.run e W x (F x)

namespace ActsWithDegree

lemma congr (f : ActsWithDegree L d F) (c : ∀ x ∈ dom n, G x = F x) (h : d ≤ k := by omega) : ActsWithDegree L k G :=
  fun e => (f e).imp fun _ b => ⟨b.1.mono h, fun W x m => by rw [c x m, b.2 W x m]⟩

lemma zero : ActsWithDegree L d fun _ => 0 := fun e => ⟨0, .zero, fun W x _ => by simpa using (L.smul e W x 0 0).symm⟩

lemma add (f : ActsWithDegree L d F) (g : ActsWithDegree L d G) : ActsWithDegree L d fun x => F x + G x := fun e => by
  obtain ⟨_, a, p⟩ := f e; obtain ⟨_, b, q⟩ := g e
  exact ⟨_, a.add b, fun W x m => by simp [L.add, p W x m, q W x m]⟩

lemma smul (f : ActsWithDegree L d F) (g : ActsWithDegree times k c) (h : k + d ≤ w := by omega) : ActsWithDegree L w fun x => c x • F x := fun e => by
  obtain ⟨_, a, p⟩ := f e; obtain ⟨_, b, q⟩ := g e
  exact ⟨_, b.mul a h, fun W x m => by simp [L.smul, p W x m, q _ x m, times]⟩

lemma sum {κ} (s : Finset κ) {F : κ → Point n → U} (f : ∀ a, ActsWithDegree L d (F a)) : ActsWithDegree L d fun x => ∑ a ∈ s, F a x := by
  classical induction s using Finset.induction with
  | empty => exact zero
  | insert a s m h => simpa [m] using (f a).add h

lemma deg (f : ActsWithDegree L d F) (e) (c : ∀ W, ∀ x ∈ dom n, B W x = L.run e W x (F x)) : Deg d B := by
  obtain ⟨A, a, p⟩ := f e
  convert a; exact FormOperator.ext fun W x m => (c W x m).trans (p W x m).symm

lemma cl {o} {h : Period n → Coef n} (f : ActsWithDegree (cliffordAction o) d fun x a => h a x) (e) : Deg d (clOp o e h) := f.deg e fun _ _ _ => clOp_apply ..
lemma mul {h : Coef n} (f : ActsWithDegree times d h) (e) : Deg d (mul (h.bar e)) := f.deg e fun _ _ _ => rfl
lemma wd {X : SmoothVectorField n} (f : ActsWithDegree derives d X) (e) : Deg d (wd e X) := f.deg e fun _ _ m => wd_apply m ..

end ActsWithDegree

lemma actsWithDegree_clifford_of_deg {o} {h : Period n → Coef n} (f : ∀ e, Deg d (clOp o e h)) : ActsWithDegree (cliffordAction o) d fun x a => h a x :=
  fun e => ⟨_, f e, fun _ _ _ => clOp_apply ..⟩

lemma wd_clOp (e o e') (X : SmoothVectorField n) (h : Period n → Coef n) :
    wd e X * clOp o e' h - clOp o e' h * wd e X = clOp o e' fun a => (h a).der (e != e') X := by
  simp only [clOp, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, wd_mul, add_mul, mul_assoc, wd_cliff, ← mul_assoc, add_sub_cancel_left]
  exact congrArg (· * _) (mul_congr fun x _ => wirtinger_tw _ _ _ _)

lemma der_shift (h : Coef n) (m : x ∈ dom n) {v} (u : ℂ) (k : ∀ t : ℂ, h (shift (t • v) x) = h x + t * u) (e) :
    h.der e (flatVectorField v) x = (if e then 0 else 1) * u := by
  simp only [shift_eq, flatVectorField_smul] at k
  exact (wirtinger_of_affine_on_line (h.smooth.diff m) k e).trans (by simp)

def steady (n : ℕ) : Subalgebra ℂ (Coef n) where
  carrier := {h | h ∈ invs n ∧ ∀ v, ∀ x ∈ dom n, h (shift v x) = h x}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun v x m => by simp [a.2 v x m, b.2 v x m]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun v x m => by simp [a.2 v x m, b.2 v x m]⟩
  algebraMap_mem' _ := ⟨algebraMap_mem _ _, fun _ _ _ => rfl⟩

lemma steady_base {h : Coef n} (b : IsBase h) : h ∈ steady n := ⟨b.mem, fun v _ => b.shift v⟩

lemma actsWithDegree_times_const (c : ℂ) : ActsWithDegree times 0 fun _ : Point n => c := fun e => ⟨_, .const (tw e c), fun _ _ _ => rfl⟩

lemma actsWithDegree_times_of_mem_steady {h : Coef n} (s : h ∈ steady n) : ActsWithDegree times 0 h := fun e => ⟨mul (h.bar e), .of le_rfl (s.1 e) (fun e' v => by
  convert Deg.zero; rw [ad, flatDeriv, wd_mul, add_sub_cancel_left, ← map_zero mul]
  exact mul_congr fun x m => (der_shift _ m 0 (by simp [s.2 _ x m]) _).trans (by simp))
  fun _ _ _ _ => ⟨1, by simpa [(mul_wedgeOp ..).eq] using Deg.zero⟩, fun _ _ _ => rfl⟩

def SmoothAwayFromZero {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (H : (Fin n → ℂ) → U) : Prop := ∀ p, p ≠ 0 → ContDiffAt ℝ ∞ H p

def SmoothAwayFromZero.coef {H : (Fin n → ℂ) → ℂ} (s : SmoothAwayFromZero H) : Coef n :=
  .of (fun x => H x.2.1) fun x m => ContDiffAt.comp (g := H) x (s _ m.1) contDiffAt_snd.fst

lemma SmoothAwayFromZero.steady {H : (Fin n → ℂ) → ℂ} (s : SmoothAwayFromZero H) : s.coef ∈ steady n :=
  steady_base ⟨fun z => H z.1, fun z h _ => (s _ h).comp z contDiffAt_fst, fun _ _ => rfl⟩

lemma SmoothAwayFromZero.dg {H : (Fin n → ℂ) → ℂ} (s : SmoothAwayFromZero H) : ActsWithDegree times 0 fun x : Point n => H x.2.1 := actsWithDegree_times_of_mem_steady s.steady

lemma smoothAwayFromZero_proj (v : Fin n → ℂ) (j) : SmoothAwayFromZero (proj · v j) := fun _ h => .sum fun a _ => contDiffAt_const.mul (contDiffAt_ell h a j)

lemma steady_dual (i : Fin n) : dualP i ∈ steady n := ⟨dualP_mem_invariants i, by simp [dualP]⟩

lemma actsWithDegree_times_beta (i : Fin n) : ActsWithDegree times 1 fun x => beta x i := fun e => ⟨mul ((βC i).bar e), .of (by omega) (βC_mem i e) (fun e' v => by
  rw [ad, flatDeriv, wd_mul, add_sub_cancel_left]
  refine (((smoothAwayFromZero_proj (v ∘ .inr) i).dg.add (((smoothAwayFromZero_proj (v ∘ .inl) i).dg.smul (w := 0) (actsWithDegree_times_of_mem_steady (steady_base isBase_yCoord))).smul
    (actsWithDegree_times_const (-1)))).smul (actsWithDegree_times_const (if e' != e then 0 else 1))).deg e fun W x m => ?_
  refine congrArg (· • W x) ((wirtinger_tw _ _ _ _).trans (congrArg _ (der_shift (βC i) m _ (fun t => ?_) _)))
  simp [βC_shift _ m, SmoothAwayFromZero.coef, proj, mul_assoc, ← mul_sum]; ring)
  fun _ _ _ _ => ⟨1, by simpa [(mul_wedgeOp ..).eq] using Deg.zero⟩, fun _ _ _ => by simp [times, beta_apply]⟩

lemma differentialOrder_flat (v : Flat n) : ActsWithDegree derives (-1) (flatVectorField v) := fun e =>
  ⟨_, .raise (.flat e v) (flatDeriv_mem_ops e v) fun _ _ => sub_eq_zero.2 (flatDeriv_commute ..), fun _ _ m => wd_apply m ..⟩

lemma ad_clOp {h : Period n → Coef n} (s : ∀ a v, ∀ x ∈ dom n, h a (shift v x) = h a x) (e v o e') : ad e v (clOp o e' h) = 0 := by
  rw [ad, flatDeriv, wd_clOp]
  exact FormOperator.ext fun W x m => by simp [clOp_apply, clAt, fun a => der_shift (h a) m (v := v) 0 (by simp [s _ _ x m])]

lemma piC_apply (k) : piC k x = ((gm x)⁻¹ *ᵥ x.2.1) k := by simp [piC, mulVec, dotProduct, gm]

lemma Cov.dg {h : Period n → Coef n} (c : Cov w h) : ActsWithDegree (cliffordAction true) (-w) fun x a => h a x := by
  refine actsWithDegree_clifford_of_deg fun e => .raise (.cov e c) ?_ fun _ _ => ad_clOp ?_ ..
  · cases c
    · exact wedgeOp_inl_mem e fun _ => (isBase_ellCoef ..).mem
    · exact wedgeOp_inl_mem e dualP_mem_invariants
    · refine wedgeOp_mem e (Sum.elim 0 pC) (·.rec (fun _ => zero_mem _) fun i => (isBase_pCoord i).mem) ?_
      rintro x - (_ | _) <;> simp [coframe, piC, mul_comm]
  · rintro (i | i) v x m <;> cases c <;> try simp [dualP]
    simp only [piC_apply, gm, shift_inv, shift_p, ← mulVec_mulVec, sub_mulVec, nil_mulVec, one_mulVec, sub_zero]

lemma timesG_apply (s : Fin n → Coef n) (k) : timesG s k x = ((s · x) ᵥ* gm x) k := by simp [timesG, vecMul, dotProduct, gm]

lemma actsWithDegree_contraction_of_times {h : Period n → Coef n} (o : 0 ≤ d) (m : ∀ e, contractOp e h ∈ ops n)
    (y : ∀ e v e', Deg (d - 1) (ad e v (clOp false e' h)))
    (c : ∀ w k, Cov w k → ActsWithDegree times (d - w) fun x => ∑ a, k a x * h a x) : ActsWithDegree (cliffordAction false) d fun x a => h a x :=
  actsWithDegree_clifford_of_deg fun e => .of o (m e) (y · · e) fun w k e' s => ⟨-1, by
    rw [neg_one_smul, sub_neg_eq_add, add_comm]
    change Deg _ (ac _ (contractOp e h))
    rw [ac_wedgeOp_contractOp]; split_ifs
    exacts [ActsWithDegree.mul ((c w k s).congr (by simp)) _, .zero]⟩

lemma actsWithDegree_contraction_covector {s : Fin n → Coef n} (c : ∀ i, s i ∈ steady n) (h : 1 ≤ d ∨ 0 ≤ d ∧ ∀ x ∈ dom n, (s · x) ⬝ᵥ x.2.1 = 0) :
    ActsWithDegree (cliffordAction false) d fun x a => (Sum.elim 0 (timesG s) a : Coef n) x := by
  have key {d : ℤ} {s : Fin n → Coef n} (c : ∀ i, s i ∈ steady n) (o : 0 ≤ d) (p : ActsWithDegree times (d - 1) fun x => (s · x) ⬝ᵥ x.2.1)
      (q : ∀ v, ActsWithDegree (cliffordAction false) (d - 1) fun x => ((s · x) ⬝ᵥ x.2.1) • fun a => (Sum.elim 0 (timesG fun j => (smoothAwayFromZero_proj v j).coef) a : Coef n) x) :
      ActsWithDegree (cliffordAction false) d fun x a => (Sum.elim 0 (timesG s) a : Coef n) x := by
    refine actsWithDegree_contraction_of_times o (fun e => contractOp_timesG_mem e fun i => (c i).1) (fun e v e' => ?_) fun w k t => ?_
    · rw [ad, flatDeriv, wd_clOp]
      refine ActsWithDegree.cl (((q (v ∘ .inl)).smul (w := d - 1) (actsWithDegree_times_of_mem_steady (algebraMap_mem _ (if e != e' then 0 else 1)))).congr fun x m =>
        funext fun a => der_shift _ m _ (fun t => ?_) _) _
      rcases a with a | a; simp
      have : proj x.2.1 (fun a => (t • v) (.inl a)) = t • proj x.2.1 (v ∘ .inl) := by ext; simp [proj, mul_assoc, mul_sum]
      simp [timesG_apply, (c _).2 _ x m, gm, shift_g, nil_eq, this, Matrix.add_mul, vecMul_add, ← vecMul_vecMul, vecMul_vecMulVec,
        smul_vecMul, vecMul_smul, -Pi.smul_apply]; simp [timesG_apply, gm]; exact .inl (.inl rfl)
    · cases t
      · exact (ActsWithDegree.zero (d := d - 2)).congr (by simp)
      · exact (ActsWithDegree.zero (d := d - 1)).congr (by simp)
      refine p.congr fun x m => ?_
      simp [piC_apply, timesG_apply]
      rw [← dotProduct, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, gm_inv m, vecMul_one]
  have flat {d : ℤ} {s : Fin n → Coef n} (c : ∀ i, s i ∈ steady n) (o : 0 ≤ d) (z : ∀ x ∈ dom n, (s · x) ⬝ᵥ x.2.1 = 0) :=
    key c o (ActsWithDegree.zero.congr z le_rfl) fun _ => ActsWithDegree.zero.congr (fun x m => by simp [z x m]) le_rfl
  rcases h with h | h; swap
  · exact flat c h.1 h.2
  have p : ActsWithDegree times (d - 1) fun x => (s · x) ⬝ᵥ x.2.1 :=
    (actsWithDegree_times_of_mem_steady (sum_mem (t := univ) fun i _ => mul_mem (c i) (steady_base (isBase_pCoord i)))).congr (by simp [dotProduct])
  exact key c (by omega) p fun v => (flat (fun j => (smoothAwayFromZero_proj v j).steady) le_rfl fun _ _ => proj_dot ..).smul p

lemma actsWithDegree_contraction_vector {s : Fin n → Coef n} (c : ∀ i, s i ∈ steady n) (h : 2 ≤ d ∨ 1 ≤ d ∧ s = pC) :
    ActsWithDegree (cliffordAction false) d fun x a => (Sum.elim s 0 a : Coef n) x := by
  have p {t : Fin n → Coef n} (k : ∀ i, t i ∈ steady n) := actsWithDegree_times_of_mem_steady (sum_mem (t := univ) fun i _ => mul_mem (k i) (c i))
  refine actsWithDegree_contraction_of_times (by omega) (fun e => contractOp_mem e (Sum.elim s 0) (·.rec (fun i => (c i).1) fun _ => zero_mem _) ?_)
    (fun e v e' => ?_) fun w k t => ?_
  · rintro x - (_ | _) <;> simp [dualFrame_inl]
  · rw [ad_clOp]; exact .zero
    rintro (i | i); exacts [(c i).2, by simp]
  rcases t with a | _ | _
  · rcases h with h | ⟨-, rfl⟩
    · exact (p fun i => steady_base (isBase_ellCoef a i)).congr (by simp)
    · exact ActsWithDegree.zero.congr (by simp [ell_dot]) le_rfl
  · exact (p steady_dual).congr (by simp)
  · exact ActsWithDegree.zero.congr (by simp) le_rfl

lemma actsWithDegree_clifford_coframe (i : Fin n) : ActsWithDegree (cliffordAction true) 0 fun x a => coframe (.inr i) a x := actsWithDegree_clifford_of_deg fun e' =>
  .of le_rfl (IsGen.wedge e' _).mem (fun e v => by
    rw [ad, flatDeriv, wd_clOp]
    refine ActsWithDegree.cl ((Cov.nu.dg.smul (w := -1) (((smoothAwayFromZero_proj (v ∘ .inl) i).dg.smul (w := 0) (actsWithDegree_times_const (-1))).smul (w := 0)
      (actsWithDegree_times_const (if e != e' then 0 else 1)))).congr fun x m => funext fun a => (der_shift _ m _ (fun t => ?_) _).trans (mul_assoc ..).symm) _
    rcases a with a | a; simp [coframe]
    simp [coframe, shift_inv, Matrix.mul_sub, nil_eq, mul_vecMulVec, vecMulVec_apply, piC_apply, gm, SmoothAwayFromZero.coef, proj, mul_assoc, ← mul_sum]
    ring) fun _ h e _ => ⟨-1, by
      rw [neg_one_smul, sub_neg_eq_add]; convert Deg.zero; exact ac_wedgeOp e' e _ h⟩

end FormsAsCovers.Infinity.Tail
