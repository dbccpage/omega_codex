import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.VanishingTail

namespace FormsAsCovers.Infinity.True.ResonantSeries

open Newton Thom Finset Filter Topology
open Capelli (extend leafForms Mat Weights)
open Tail (SmoothingParameters Fine avg hop avg_apply)
open scoped ContDiff MatrixGroups

noncomputable section

variable {n m N : ℕ} {x : Point n} {B : FormOperator n} {U : Forms n} {ht : Mat n → ℝ} {f : Weights n} {Ω : Type} [MeasurableSpace Ω]

theorem contDiffAt_flatTranslation (δ : ℂ) {y : Point n × Flat n} (h : y.1 ∈ dom n) : ContDiffAt ℝ ∞ (fun y : Point n × Flat n => hop (δ • y.2) y.1) y := by
  simpa [Tail.ScaledFlatTranslation, Function.comp_def] using (Tail.smooth_Ph (ι := Unit) 0 ((), y.1, δ • y.2) h).comp (f := fun y : Point n × Flat n => (y.1, δ • y.2)) y (by fun_prop)

theorem avg_fam (k : Kernel n Ω) (δ : ℂ) : avg k δ ∈ fam n := fun Φ s => by
  have f (z : (Point n × ℂ) × Flat n) (m : z.1.1 ∈ dom n) : ContDiffAt ℝ ∞ (fun z : (Point n × ℂ) × Flat n => Φ z.1.2 (hop (δ • z.2) z.1.1)) z :=
    ContDiffAt.comp (g := fun z : Point n × ℂ => Φ z.2 z.1) (f := fun z : (Point n × ℂ) × Flat n => (hop (δ • z.2) z.1.1, z.1.2)) z (s _ (Tail.flatTranslate_mem_dom _ m))
      (((contDiffAt_flatTranslation δ (y := (z.1.1, z.2)) m).comp (f := fun z : (Point n × ℂ) × Flat n => (z.1.1, z.2)) z (by fun_prop)).prodMk (by fun_prop))
  have o := (isOpen_dom (n := n)).preimage (continuous_fst (Y := ℂ))
  refine ⟨fun z m => (k.contDiffAt_integral o f m).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds m) fun z m => avg_apply k δ _ m), fun e Ψ d t x hx => ?_⟩
  let F (z : ℂ × Flat n) := Φ z.1 (hop (δ • z.2) x)
  have h : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun z => (f ((x, z.1), z.2) hx).comp (f := fun z : ℂ × Flat n => ((x, z.1), z.2)) z (by fun_prop)
  have i (u) := k.integrable_smul (F := fun v => fderiv ℝ F (t, v) (u, 0)) (by have := h.continuous_fderiv (by simp); fun_prop)
  have p (v u) : fderiv ℝ (fun t => Φ t (hop (δ • v) x)) t u = fderiv ℝ F (t, v) (u, 0) := by
    have := ((h.differentiable (by simp) (t, v)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t v)).fderiv
    exact DFunLike.congr_fun this u
  have q := (k.deriv_integral (F := F) isOpen_univ (fun _ _ => h.contDiffAt) (Set.mem_univ t)).2
  simp only [avg_apply k δ _ hx, ← d t _ (Tail.flatTranslate_mem_dom _ hx), wirtingerDeriv, p]
  erw [q, q, ← MeasureTheory.integral_smul, ← MeasureTheory.integral_sub (i _) ((i _).smul (tw e Complex.I)), ← MeasureTheory.integral_smul]
  congr 1; funext a; simp only [Pi.smul_apply]; module

def total (π : SmoothingParameters) (j : ℕ) : FormOperator n := π.omega j - d₁ * d₂ * π.potential

section

variable {T : Subalgebra ℂ (FormOperator n)} (o : diffOps n ≤ T)
include o

theorem hat_mem (k : B ∈ T) : hat B ∈ T :=
  have p := o (ops_le d₁_mem); have q := o (ops_le d₂_mem)
  sub_mem (add_mem (sub_mem (mul_mem (mul_mem p q) k) (mul_mem (mul_mem p k) q)) (mul_mem (mul_mem q k) p)) (mul_mem (mul_mem k q) p)

theorem smoother_mem (k : ∀ δ, Tail.K₁ δ ∈ T) (ε : ℝ) (L) : Tail.smoother ε L ∈ T ∧ Tail.homotopy ε L ∈ T := by
  induction L with
  | nil => exact ⟨one_mem _, zero_mem _⟩
  | cons d L s => exact ⟨mul_mem (sub_mem (one_mem _) (hat_mem o (k _))) s.1, add_mem s.2 (mul_mem (k _) s.1)⟩

theorem total_mem (newton : ∀ R, P R ∈ T ∧ K R ∈ T) (k : ∀ δ, Tail.K₁ δ ∈ T) (π j) : total π j ∈ T := by
  have dd := o (ops_le IsDifferentialOfDegree.both.mem); have s := smoother_mem o k
  have z (j : ℕ) : Z j ∈ T := add_mem (newton _).1 (mul_mem dd (sum_mem fun i _ => sub_mem (mul_mem (newton _).1 (newton _).2) (mul_mem (newton _).2 (newton _).1)))
  have l (R r : ℝ) : π.link R r ∈ T := sub_mem (mul_mem (s _ _).1 (s _ _).2) (mul_mem (s _ _).2 (s _ _).1)
  exact sub_mem (add_mem (mul_mem (s _ _).1 (z j)) (mul_mem dd (sum_mem fun i _ => mul_mem (sub_mem (l _ _) (l _ _)) (z i))))
    (mul_mem dd (neg_mem (add_mem (newton 1).2 (mul_mem (s _ _).2 (newton 1).1))))

end

structure PreservesBounded (B : FormOperator n) : Prop where
  fam : B ∈ fam n
  right (γ) : Commute (right γ) B
  bdd {ι : Type} {w : ι → ℝ} {U : ι → Forms n} : (Bdd (dom n) w fun i => U i) → Bdd (dom n) w fun i => B (U i)
  within (r) : ∃ s, ∀ W ∈ within n r, B W ∈ within n s

def boundedPreservingSubalgebra (n : ℕ) : Subalgebra ℂ (FormOperator n) where
  carrier := {B | B ∈ fam n ∧ (∀ {ι : Type} {w : ι → ℝ} {U : ι → Forms n}, (Bdd (dom n) w fun i => U i) → Bdd (dom n) w fun i => B (U i)) ∧
    ∀ r, ∃ s, ∀ W ∈ within n r, B W ∈ within n s}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun u => a.2.1 (b.2.1 u), fun r => let ⟨s, p⟩ := b.2.2 r; (a.2.2 s).imp fun _ q W w => q _ (p W w)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun u => (a.2.1 u).add (b.2.1 u), fun r => let ⟨s, p⟩ := a.2.2 r; let ⟨t, q⟩ := b.2.2 r
    ⟨max s t, fun W w => add_mem (within_mono le_sup_left (p W w)) (within_mono le_sup_right (q W w))⟩⟩
  algebraMap_mem' c := ⟨algebraMap_mem _ c, (·.op (algebraMap_mem _ c)), fun r => ⟨r, fun _ => Submodule.smul_mem _ c⟩⟩

theorem PreservesBounded.of (h : B ∈ boundedPreservingSubalgebra n) (c : ∀ γ, Commute (Newton.right γ) B) : PreservesBounded B := ⟨h.1, c, h.2.1, h.2.2⟩

theorem diffOps_le_firm : diffOps n ≤ boundedPreservingSubalgebra n := fun _ b => ⟨diffOps_fam b, (·.op b), fun r => ⟨r, diffOps_within b⟩⟩

theorem bdd_kernel {ι : Type} {w} {U : ι → Forms n} (u : Bdd (dom n) w fun i => U i) (k : Kernel n Ω) (Φ : Point n × Flat n → Point n)
    (s : ∀ z, z.1 ∈ dom n → ContDiffAt ℝ ∞ Φ z ∧ Φ z ∈ dom n) (e : ∀ W, ∀ x ∈ dom n, B W x = ∫ a, k.φ a • W (Φ (x, k.pos a)) ∂k.μ) : Bdd (dom n) w fun i => B (U i) := by
  obtain ⟨b, l⟩ := k.bounded
  exact (Bdd.kernel k l (F := fun i z => U i (Φ z)) (fun i z m => ((U i).smooth _ (s z m).2).comp z (s z m).1)
    ((u.reindex Prod.fst).move (Φ := Φ ∘ Prod.swap) (t := fun a : ι × Metric.closedBall (0 : Flat n) b => a.2.1) isOpen_univ isOpen_dom
      (fun z m => (s z.swap m.2).1.comp z (contDiffAt_snd.prodMk contDiffAt_fst)) (fun z m => (s z.swap m.2).2) (isCompact_closedBall 0 b) (Set.subset_univ _)
      (·.2.2))).congr fun i => e _

theorem within_of_spreads {B} (b : B ∈ Tail.spreads n) (r) : ∃ s, ∀ W ∈ within n r, B 1 W ∈ within n s := (b r).imp fun _ h => by simpa using h 1 le_rfl

theorem conv_mem_firm (k : Kernel n Ω) (R) : conv k R ∈ boundedPreservingSubalgebra n := ⟨conv_fam _ _, fun u => bdd_kernel u k (fun z => shift (R • z.2) z.1)
  (fun z m => ⟨(contDiffAt_shift (z := (z.1, R • z.2)) m).comp (f := fun z : Point n × Flat n => (z.1, R • z.2)) z (by fun_prop), (shift_mem ..).2 m⟩) fun W _ => conv_apply _ R W,
    by simpa using within_of_spreads (Tail.mild_spreads (mild_dilate (IsMild.conv k).mem R))⟩

theorem tail_kernel_mem_firm (δ) : Tail.K₁ δ ∈ boundedPreservingSubalgebra n := by
  let T : Subalgebra ℂ (FormOperator n) :=
    { carrier := {B | ∀ {ι : Type} {w : ι → ℝ} {U : ι → Forms n}, (Bdd (dom n) w fun i => U i) → Bdd (dom n) w fun i => B (U i)}
      mul_mem' a b _ _ _ u := a (b u)
      add_mem' a b _ _ _ u := (a u).add (b u)
      algebraMap_mem' c _ _ _ u := u.op (algebraMap_mem _ c) }
  have o : diffOps n ≤ fam n ⊓ T := fun _ b => ⟨diffOps_fam b, (diffOps_le_firm b).2.1⟩
  have := Tail.K₁_of δ (fam n ⊓ T) (fun _ m => o (ops_le m)) ⟨avg_fam _ δ, fun u => bdd_kernel u (Tail.newton n) (fun z => hop (δ • z.2) z.1)
    (fun _ m => ⟨contDiffAt_flatTranslation δ m, Tail.flatTranslate_mem_dom _ m⟩) fun W _ => avg_apply _ δ W⟩ fun _ _ _ => o (mul_mem_diffOps _)
  exact ⟨this.1, this.2, within_of_spreads (Tail.K₁_spreads fun _ => δ)⟩

theorem newton_operators_mem_firm (R) : P R ∈ boundedPreservingSubalgebra n ∧ K R ∈ boundedPreservingSubalgebra n := by
  have o := diffOps_le_firm (n := n)
  have k (R) : K₀ R ∈ boundedPreservingSubalgebra n := Subalgebra.smul_mem _ (mul_mem (mul_mem (o (ops_le gauge_mem.1.1)) (mul_mem (o (ops_le lefschetz_mem)) (conv_mem_firm ..))) (o (ops_le gauge_mem.1.2))) _
  have : made n ≤ boundedPreservingSubalgebra n := Algebra.adjoin_le <| by rintro _ (rfl | ⟨R, rfl | rfl⟩); exacts [o (ops_le IsDifferentialOfDegree.both.mem), k R, hat_mem o (k R)]
  exact ⟨this (P_made R), this (K_made R)⟩

structure Scheme (n : ℕ) where
  op : ℕ → FormOperator n
  fine (j) : Fine 0 (op j)
  mem (j) : op j ∈ boundedPreservingSubalgebra n
  fibre (j) {b c} {W : Forms n} : d₁ W ∈ ideal n b c → d₂ W ∈ ideal n b c → op j W - W ∈ ideal n b c

def scheme (π : SmoothingParameters) : Scheme n where
  op := total π
  fine j := (π.fine j).sub (Fine.dd.mul π.fine_potential)
  mem := total_mem diffOps_le_firm newton_operators_mem_firm tail_kernel_mem_firm π
  fibre j _ _ _ p q := by convert π.fibre j p q using 1; simp only [total, LinearMap.sub_apply, Module.End.mul_apply]; abel

variable (π : Scheme n) (j : ℕ)

theorem total_fam : π.op j ∈ fam n := (π.mem j).1

theorem firm_partial_sum_op : PreservesBounded (π.op j) := .of (π.mem j) (π.fine j).right

theorem total_graph [NeZero n] (f : Weights n) {b} (z : b ≠ 0) : π.op j (extend b (W f)) - W f ∈ ideal n b 0 := by
  have e := Capelli.extend_sub_mem z (W f)
  simpa using add_mem (π.fibre j (W := extend b (W f)) (by simpa only [map_sub, sub_add_cancel] using add_mem (d₁_ideal e) (W_closed f z).1)
    (by simpa only [map_sub, sub_add_cancel] using add_mem (d₂_ideal e) (W_closed f z).2)) e

theorem ops_fam {A} (a : A ∈ ops n) (b : B ∈ fam n) : A * B ∈ fam n := mul_mem (diffOps_fam (ops_le a)) b

theorem d₁_diag (b : B ∈ fam n) (U) : d₁ (diag B U) = diag (d₁ * B) U + wedgeDy true (diag B (vary true U)) := Forms.ext fun x _ => by
  rw [Forms.add_apply, diag_apply (ops_fam d₁_mem b)]
  simp [d₁, del_diag _ b, theta_diag _ b, diag_apply (ops_fam (del_mem _) b), diag_apply (ops_fam (theta_mem _) b), add_assoc]

theorem d₂_diag (b : B ∈ fam n) (U) : d₂ (diag B U) = diag (d₂ * B) U + wedgeDy false (diag B (-vary false U)) := Forms.ext fun x _ => by
  rw [Forms.add_apply, diag_apply (ops_fam d₂_mem b)]
  simp [d₂, del_diag _ b, theta_diag _ b, diag_apply (ops_fam (del_mem _) b), diag_apply (ops_fam (theta_mem _) b)]; abel

theorem first_differential_wedgeDy (U : Forms n) : d₁ (wedgeDy false U) = -wedgeDy false (d₁ U) := Forms.ext fun x hx => by
  have a : d₁ (dyWedgeOperator false U) = -dyWedgeOperator false (d₁ U) := by simp [d₁, del_dyWedgeOperator, theta_dyWedgeOperator]; abel
  have b (V : Forms n) : d₁ (mul (detCoef.bar false) V) = mul (detCoef.bar false) (d₁ V) := by
    simp only [d₁, LinearMap.add_apply, del_det, theta_det]; simp
  simp only [dyWedgeOperator_eq, Module.End.mul_apply, b] at a
  exact smul_right_injective _ hx.2 (by simpa using congrArg (· x) a)

theorem _root_.FormsAsCovers.Infinity.Tail.Fine.extend (h : Fine 0 B) (u : U ∈ leafForms n m) {b} (z : b ≠ 0) : B (extend b U) ∈ leafForms n m :=
  ⟨isLeafForm_iff.2 (h.leaf 0 _ (isLeafForm_iff.1 (Capelli.extend_slides z u.1).leaf)), IsDegree.op (Capelli.extend_degree u.2) (h.scales _) (by simp)⟩

theorem diag_leaf (b : B ∈ fam n) (v : ∀ b ≠ 0, B (extend b U) ∈ leafForms n m) : diag B U ∈ leafForms n m := by
  replace v (x : Point n) : ∃ V ∈ leafForms n m, ∀ y, detAt y = detAt x → diag B U y = V y := by
    by_cases z : detAt x = 0
    · exact ⟨0, zero_mem _, fun y e => Forms.apply_of_notMem _ fun m => m.2 (e.trans z)⟩
    · exact ⟨_, v _ z, fun y e => e ▸ diag_apply b _ y⟩
  choose V v e using v
  refine ⟨⟨fun c d u a b x s => ?_, fun x => ?_, fun x => ?_⟩, fun x => ?_⟩ <;> rw [e x x rfl]
  exacts [e x (rescale c d x) rfl ▸ (v x).1.invariant c d u a b x s, (v x).1.hol x, (v x).1.anti x, (v x).2 x]

theorem right_diag (b : B ∈ fam n) (γ U x) : right γ (diag B U) x = right γ (B (extend (detAt x) U)) x := by
  rw [right_apply, diag_apply b, detAt_right, right_apply]

theorem diag_fixed (b : B ∈ fam n) {γ} (c : Commute (right γ) B) (u : right γ U = U) : right γ (diag B U) = diag B U := Forms.ext fun x _ => by
  rw [right_diag b, Tail.commute_apply c, Tail.commute_apply (Capelli.right_extend γ _), u, diag_apply b]

def Derived (f : Weights n) (U : Forms n) : Prop := ∃ A ∈ ops n, A ∈ good n 0 ∧ A (W f) = U

namespace Derived

theorem self : Derived f (W f) := ⟨1, one_mem _, good_one, rfl⟩

theorem neg : Derived f U → Derived f (-U)
  | ⟨A, a, g, e⟩ => ⟨-A, neg_mem a, neg_mem g, e ▸ rfl⟩

theorem vary (e) : Derived f U → Derived f (vary e U)
  | ⟨_, a, g, h⟩ => ⟨_, mul_mem (vary_ops e) a, good_mul (vary_good e) g (zero_add _), h ▸ rfl⟩

variable [NeZero n] (u : Derived f U)
include u

theorem leaf : U ∈ leafForms n (2 * (n - 1)) := by
  obtain ⟨A, -, g, rfl⟩ := u
  have b := good_basic g (basic_of_leaf (W_nice.leaf f))
  rw [zero_add] at b
  exact ⟨basic_leaf b, basic_degree b⟩

theorem fixed {γ} (z : Fixes γ f) : right γ U = U := by
  obtain ⟨A, a, -, rfl⟩ := u
  rw [Tail.commute_apply (right_ops γ a), z.right W_nice]

theorem total_leaf : diag (π.op j) U ∈ leafForms n (2 * (n - 1)) := diag_leaf (total_fam π j) fun _ => (π.fine j).extend u.leaf

theorem total_fixed {γ} (z : Fixes γ f) : right γ (diag (π.op j) U) = diag (π.op j) U := diag_fixed (total_fam π j) ((π.fine j).right γ) (u.fixed z)

theorem bdd (h : PreservesBounded B) (m : IsModerate N ht) (b : BoundedBy ht f) {L : Set ℂ} (compact : IsCompact L) (z : ∀ b ∈ L, b ≠ 0) :
    (∃ r, ∀ b ∈ L, B (extend b U) ∈ within n r) ∧ Bdd (dom n) (fun a : SL(n, ℂ) × L => ht (a.1 · ·)) fun a => right a.1 (B (extend a.2 U)) := by
  obtain ⟨⟨A, a, -, rfl⟩, r, inside⟩ := And.intro u (W_nice.within f)
  refine ⟨(h.within _).imp fun _ next _ i => next _ (extend_within (diffOps_within (ops_le a) _ inside) (z _ i)),
    (h.bdd (Capelli.bdd_extend (((b.nice m W_nice).op (ops_le a)).reindex fun i : _ × L => i.1) compact z (·.2.2))).congr fun i x _ => ?_⟩
  rw [Tail.commute_apply (h.right _), Tail.commute_apply (Capelli.right_extend ..), Tail.commute_apply (right_ops _ a)]

theorem tame (h : PreservesBounded B) (m : IsModerate N ht) (b : BoundedBy ht f) : (fun _ : Unit => diag B U) ∈ tame (fun x : Point n => ht x.1) Unit := fun _ mem M => by
  refine ((enough_diag mem).filter_mono (show pure (ops n : Set (FormOperator n)) ≤ _ by simp [enough]) (fun _ => ht) (fun _ => B) {U | Derived f U}
    (fun _ => h.fam) (fun e _ => vary e) (fun U u L compact z => ?_) U u M).imp fun _ l _ => l 0
  obtain ⟨⟨r, inside⟩, bdd⟩ := Derived.bdd u h m b compact z
  exact m.tame (ι := ℕ × L) (fun i => inside _ i.2.2) (bdd.reindex fun i : (ℕ × L) × _ => (i.2, i.1.2))

end Derived

def Serves (u : ℝ) (ht : Mat n → ℝ) (f : Weights n) (r := 1) : Prop := ∀ {U}, Derived f U → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
  PartialSumsConverge r u fun j (a : SL(n, ℂ) × L) => (ht (a.1 · ·) : ℂ)⁻¹ • right a.1 (π.op j (extend a.2 U))

theorem Serves.smul {π : Scheme n} {u r} (h : Serves π u ht f r) (c : ℂ) : Serves π u ht (c • f) r := by
  rintro _ ⟨A, a, g, rfl⟩ L l z
  simpa only [map_smul, smul_comm c] using (h ⟨A, a, g, rfl⟩ L l z).smul c

attribute [local irreducible] SmoothingParameters.omega in
theorem exists_closes {k q t u ht} {f : Weights (k + 2)} (o : 0 ≤ t) (h : t < u) (c : Tail.Tempered t q ht f) (r) : ∃ π : SmoothingParameters, ∀ {U}, Derived f U → ∀ L : Set ℂ, IsCompact L →
    (∀ b ∈ L, b ≠ 0) → Tail.Closes r u fun j (a : SL(k + 2, ℂ) × L) => (ht (a.1 · ·) : ℂ)⁻¹ • right a.1 (π.omega j (extend a.2 U)) := by
  obtain ⟨N, m⟩ := Tail.xi_moderate (n := k + 2) o
  refine (Tail.closes k (r + q) o h).imp fun π p => ?_
  rintro _ ⟨A, a, g, rfl⟩ L l z
  have e (γ : SL(k + 2, ℂ)) (b V) : right γ (extend b (A V)) = extend b (A (right γ V)) := Tail.commute_apply ((Capelli.right_extend γ b).mul_right (right_ops γ a)) V
  have w (γ : SL(k + 2, ℂ)) (j V) : right γ (π.omega j V) = π.omega j (right γ V) := Tail.commute_apply ((π.fine j).right γ) V
  have leaf (f) := Derived.leaf (f := f) ⟨A, a, g, rfl⟩
  have := Tail.Coefficient.closes (u := u) c π (fun b : L => extend b * A) (fun b => mul_mem (Capelli.extend_special (z b b.2)) g.1.1) r fun f b => ?_
  · simpa only [map_smul, Tail.W_shift, w, e, Module.End.mul_apply] using this
  obtain ⟨b, C, c⟩ := W_nice.bdd b
  simp only [Tail.W_shift] at b
  have inside (i) : W (f i) ∈ within _ C := fun x m l => by
    rw [show f i = Tail.shiftW 1 (f i) from Weights.ext fun g h => by rw [Tail.shiftW, Weights.of_apply h]; exact congrArg _ (Matrix.mul_one (.of g)).symm]
    exact c (i, 1) x m (l.trans_le ((pi_norm_le_iff_of_nonneg (Thom.rho_nonneg x)).2 fun a =>
      (norm_mul_le_of_le (Newton.norm_le_len _ a.1) (Newton.norm_le_len (βC · x) a.2)).trans_eq (mul_comm _ _)))
  replace inside (i : SL(k + 2, ℂ) × L) := extend_within (diffOps_within (ops_le a) _ (inside i.1)) (z _ i.2.2)
  simp only [Module.End.mul_apply]
  exact p _ _ _ (m.tame inside ((Capelli.bdd_extend ((b.op (ops_le a)).reindex fun a : (_ × L) × _ => (a.1.1, a.2)) l z (·.1.2.2)).congr fun a x _ => by rw [e]))
    (fun i => Capelli.extend_slides (z _ i.2.2) (leaf _).1) (fun _ => Capelli.extend_degree (leaf _).2) inside

theorem exists_serves {k q t u ht} {f : Weights (k + 2)} (o : 0 ≤ t) (h : t < u) (half : u < 2⁻¹) (c : Tail.Tempered t q ht f) (r := 1) : ∃ π, Serves π u ht f r :=
  let ⟨π, h⟩ := exists_closes o h c r
  ⟨scheme π, fun {U} d L l z => by
    convert (partialSumsConverge_of_closes (h d L l z) half).exact fun a => (ht (a.1 · ·) : ℂ)⁻¹ • right a.1 (π.potential (extend a.2 U)) using 3
    simp only [scheme, total, LinearMap.sub_apply, Module.End.mul_apply, map_sub, smul_sub, map_smul, Tail.commute_apply (right_ops _ d₁_mem), Tail.commute_apply (right_ops _ d₂_mem)]⟩

end

end FormsAsCovers.Infinity.True.ResonantSeries
