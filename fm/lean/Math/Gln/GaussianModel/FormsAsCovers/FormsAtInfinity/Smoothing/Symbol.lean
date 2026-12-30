import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Convolution
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Topology
open scoped ContDiff

variable {n : ℕ} {ι : Type}

class Scale (ι : Type) where
  lam : ι → ℝ
  one_le : ∀ i, 1 ≤ lam i

export Scale (lam)

def mat : Bool → Point n → Fin n → Fin n → ℂ
  | false, x, i, k => x.1 i k
  | true, x, i, k => invEntryCoef k i x

inductive Atom (n : ℕ)
  | entry (e : Bool) (i k : Fin n) | minor (e : Bool) (i j k m : Fin n)
  | pi (k : Fin n) | alpha (k : Fin n) | p (i : Fin n)
  deriving Fintype

def atom : Atom n → ℝ → Point n → ℂ
  | .entry e i k, l, x => mat e x i k / l
  | .minor e i j k m, l, x => (mat e x i k * mat e x j m - mat e x i m * mat e x j k) / l
  | .pi k, l, x => l * ∑ i, invEntryCoef k i x * x.2.1 i
  | .alpha k, l, x => x.2.2 k / l
  | .p i, _, x => x.2.1 i

structure Natural (H l : ℝ) (x : Point n) : Prop where
  mem : x ∈ dom n
  size : size x ≤ H
  atom (a) : ‖atom a l x‖ ≤ H
  far : l ^ 2 ≤ H * (1 + ‖fun i => βC i x‖)

lemma Natural.mono {H K l} {x : Point n} (h : Natural H l x) (k : H ≤ K) : Natural K l x :=
  ⟨h.mem, h.size.trans k, fun a => (h.atom a).trans k, h.far.trans (by gcongr)⟩

def natAt (l : ℝ) (x : Point n) : Point n →ₗ[ℂ] Point n where
  toFun ξ := (fun i k => ∑ j, x.1 i j * ξ.1 j k, fun i => (∑ j, x.1 i j * ξ.2.1 j) / l, fun k => l * ξ.2.2 k)
  map_add' _ _ := by ext <;> simp [mul_add, sum_add_distrib, add_div]
  map_smul' c _ := by ext <;> simp [mul_left_comm _ c, ← mul_sum, mul_div_assoc]

lemma natAt_apply (l : ℝ) (x ξ : Point n) : natAt l x ξ =
    (fun i k => ∑ j, x.1 i j * ξ.1 j k, fun i => (∑ j, x.1 i j * ξ.2.1 j) / l, fun k => l * ξ.2.2 k) := rfl

def tameAt (l : ℝ) (x : Point n) : Point n →ₗ[ℂ] Point n where
  toFun ξ := (fun i k => ∑ j, ξ.1 i j * x.1 j k + l * x.2.1 i * ξ.2.1 k, fun i => ∑ j, ξ.1 i j * x.2.1 j,
    fun k => l * ξ.2.2 k)
  map_add' _ _ := by ext <;> simp [mul_add, add_mul, sum_add_distrib]; ring
  map_smul' c _ := by ext <;> simp [mul_assoc, ← mul_sum] <;> ring

lemma tameAt_apply (l : ℝ) (x ξ : Point n) : tameAt l x ξ =
    (fun i k => ∑ j, ξ.1 i j * x.1 j k + l * x.2.1 i * ξ.2.1 k, fun i => ∑ j, ξ.1 i j * x.2.1 j,
      fun k => l * ξ.2.2 k) := rfl

lemma wirtinger_comp {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup V] [NormedSpace ℂ V] {F : Y → V} {u : X → Y} {x : X}
    (f : DifferentiableAt ℝ F (u x)) (d : DifferentiableAt ℝ u x) (e v) :
    wirtingerDeriv e (fun y => F (u y)) x v = wirtingerDeriv e F (u x) (wirtingerDeriv false u x v) + wirtingerDeriv (!e) F (u x) (wirtingerDeriv true u x v) := by
  have h := fderiv_fun_comp x f d
  conv_rhs => simp only [wirtingerDeriv.eq_1 _ u, wirtinger_smul_right, wirtinger_sub_right]
  simp only [wirtingerDeriv, h, ContinuousLinearMap.comp_apply]
  cases e <;> simp [map_ofNat] <;> match_scalars <;> ring_nf

abbrev Pt (ι : Type) (n : ℕ) := ι × Point n × Flat n

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {F G : Pt ι n → V} {z : Pt ι n}

def IsSmoothFamily₂ (F : Pt ι n → V) : Prop := ∀ z : Pt ι n, z.2.1 ∈ dom n → ContDiffAt ℝ ∞ (fun y => F (z.1, y)) z.2

def der (e : Bool) (F : Pt ι n → V) (z : Pt ι n) (u : Point n × Flat n) : V :=
  wirtingerDeriv e (fun y => F (z.1, y)) z.2 u

lemma IsSmoothFamily₂.diff (f : IsSmoothFamily₂ F) (h : z.2.1 ∈ dom n) : DifferentiableAt ℝ (fun y => F (z.1, y)) z.2 :=
  (f z h).differentiableAt (by simp)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
lemma near_eq (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) (h : z.2.1 ∈ dom n) :
    (fun y => G (z.1, y)) =ᶠ[𝓝 z.2] fun y => F (z.1, y) :=
  Filter.eventually_of_mem ((isOpen_dom.preimage continuous_fst).mem_nhds h) fun y m => c (z.1, y) m

lemma IsSmoothFamily₂.congr (f : IsSmoothFamily₂ F) (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) : IsSmoothFamily₂ G :=
  fun z h => (f z h).congr_of_eventuallyEq (near_eq c h)

lemma der_congr (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) (h : z.2.1 ∈ dom n) (e u) :
    der e G z u = der e F z u := wirtingerDeriv_congr (near_eq c h) e u

lemma der_add (f : IsSmoothFamily₂ F) (g : IsSmoothFamily₂ G) (h : z.2.1 ∈ dom n) (e u) :
    der e (fun z => F z + G z) z u = der e F z u + der e G z u := wirtingerDeriv_add (f.diff h) (g.diff h) e u

lemma der_smul {c : Pt ι n → ℂ} (s : IsSmoothFamily₂ c) (f : IsSmoothFamily₂ F) (h : z.2.1 ∈ dom n) (e u) :
    der e (fun z => c z • F z) z u = c z • der e F z u + der e c z u • F z := wirtingerDeriv_smul (s.diff h) (f.diff h) e u

lemma der_mul {c d : Pt ι n → ℂ} (s : IsSmoothFamily₂ c) (f : IsSmoothFamily₂ d) (h : z.2.1 ∈ dom n) (e u) :
    der e (fun z => c z * d z) z u = c z * der e d z u + der e c z u * d z := der_smul s f h e u

lemma der_sum {κ} [Fintype κ] {F : κ → Pt ι n → V} (f : ∀ a, IsSmoothFamily₂ (F a)) (h : z.2.1 ∈ dom n) (e u) :
    der e (fun z => ∑ a, F a z) z u = ∑ a, der e (F a) z u := wirtingerDeriv_sum (fun a _ => (f a).diff h) e u

@[simp] lemma der_index (c : ι → V) (e u) : der e (fun z : Pt ι n => c z.1) z u = 0 := wirtingerDeriv_const (c z.1) e u

@[simp] lemma der_const (c : V) (e u) : der e (fun _ : Pt ι n => c) z u = 0 := wirtingerDeriv_const c e u

lemma smooth_of_forall_smooth {h : ι → Point n → V} (s : ∀ i, Smooth (h i)) : IsSmoothFamily₂ fun z : Pt ι n => h z.1 z.2.1 :=
  fun z m => (s z.1 _ m).comp z.2 contDiffAt_fst

lemma der_plain {h : ι → Point n → V} (s : ∀ i, Smooth (h i)) (m : z.2.1 ∈ dom n) (e u) :
    der e (fun z : Pt ι n => h z.1 z.2.1) z u = wirtingerDeriv e (h z.1) z.2.1 u.1 :=
  wirtinger_eq_of_eq_on_line ((smooth_of_forall_smooth s).diff m) ((s _).diff m) (fun _ => rfl) e

lemma contDiffAt_wirtinger {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X → V} {x : X}
    (f : ContDiffAt ℝ ∞ F x) (e u) : ContDiffAt ℝ ∞ (fun y => wirtingerDeriv e F y u) x := by
  have (v : X) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ F y v) x := (f.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((this _).sub ((this _).const_smul _)).const_smul _

end

variable [Scale ι] {F G : Pt ι n → ℂ} {k : ℕ}

lemma lam_pos (i : ι) : 0 < lam i := one_pos.trans_le (Scale.one_le i)

@[simp] lemma lam_ne' (i : ι) : lam i ≠ 0 := (lam_pos i).ne'

lemma lam_ne (i : ι) : (lam i : ℂ) ≠ 0 := by exact_mod_cast (lam_pos i).ne'

def Within (H : ℝ) (z : Pt ι n) : Prop := Natural H (lam z.1) z.2.1 ∧ ‖z.2.2‖ ≤ H

def Bdd (F : Pt ι n → ℂ) : Prop := ∀ H, ∃ C, ∀ z, Within H z → ‖F z‖ ≤ C

lemma Bdd.add (f : Bdd F) (g : Bdd G) : Bdd fun z => F z + G z := fun H => by
  obtain ⟨C, c⟩ := f H; obtain ⟨D, d⟩ := g H
  exact ⟨C + D, fun z w => norm_add_le_of_le (c z w) (d z w)⟩

lemma Bdd.mul (f : Bdd F) (g : Bdd G) : Bdd fun z => F z * G z := fun H => by
  obtain ⟨C, c⟩ := f H; obtain ⟨D, d⟩ := g H
  exact ⟨C * D, fun z w => norm_mul_le_of_le (c z w) (d z w)⟩

lemma Bdd.congr (f : Bdd F) (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) : Bdd G :=
  fun H => (f H).imp fun _ b z w => c z w.1.mem ▸ b z w

lemma Bdd.eventually (f : Bdd F) (H) : ∀ᶠ C in .atTop, ∀ z, Within H z → ‖F z‖ ≤ C := by
  obtain ⟨C, c⟩ := f H
  exact (Filter.eventually_ge_atTop C).mono fun _ l z w => (c z w).trans l

def field (d : Point n × Point n × Flat n) (z : Pt ι n) : Point n × Flat n :=
  (tameAt (lam z.1) z.2.1 d.1 + natAt (lam z.1) z.2.1 d.2.1, d.2.2)

def IsSymbolUpToOrder : ℕ → (Pt ι n → ℂ) → Prop
  | 0, F => IsSmoothFamily₂ F ∧ Bdd F
  | k + 1, F => IsSymbolUpToOrder k F ∧ ∀ e d, IsSymbolUpToOrder k fun z => der e F z (field d z)

namespace IsSymbolUpToOrder

lemma base (f : IsSymbolUpToOrder k F) : IsSmoothFamily₂ F ∧ Bdd F := by
  induction k with
  | zero => exact f
  | succ k h => exact h f.1

lemma congr (f : IsSymbolUpToOrder k F) (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) : IsSymbolUpToOrder k G := by
  induction k generalizing F G with
  | zero => exact ⟨f.1.congr c, f.2.congr c⟩
  | succ k h => exact ⟨h f.1 c, fun e d => h (f.2 e d) fun z m => der_congr c m _ _⟩

lemma index (c : ι → ℂ) (C : ℝ) (b : ∀ i, ‖c i‖ ≤ C) : IsSymbolUpToOrder k fun z : Pt ι n => c z.1 := by
  induction k generalizing c C with
  | zero => exact ⟨fun z _ => contDiffAt_const (c := c z.1), fun _ => ⟨C, fun z _ => b _⟩⟩
  | succ k h => exact ⟨h c C b, fun e d => (h 0 0 (by simp)).congr (by simp)⟩

lemma const (c : ℂ) : IsSymbolUpToOrder k fun _ : Pt ι n => c := index (fun _ => c) _ fun _ => le_rfl

lemma add (f : IsSymbolUpToOrder k F) (g : IsSymbolUpToOrder k G) : IsSymbolUpToOrder k fun z => F z + G z := by
  induction k generalizing F G with
  | zero => exact ⟨fun z m => (f.1 z m).add (g.1 z m), f.2.add g.2⟩
  | succ k h => exact ⟨h f.1 g.1, fun e d => (h (f.2 e d) (g.2 e d)).congr fun z m => der_add f.base.1 g.base.1 m _ _⟩

lemma mul (f : IsSymbolUpToOrder k F) (g : IsSymbolUpToOrder k G) : IsSymbolUpToOrder k fun z => F z * G z := by
  induction k generalizing F G with
  | zero => exact ⟨fun z m => (f.1 z m).mul (g.1 z m), f.2.mul g.2⟩
  | succ k h => exact ⟨h f.1 g.1, fun e d => ((h f.1 (g.2 e d)).add (h (f.2 e d) g.1)).congr
      fun z m => der_mul f.base.1 g.base.1 m _ _⟩

lemma bar (f : IsSymbolUpToOrder k F) (e) : IsSymbolUpToOrder k fun z => tw e (F z) := by
  induction k generalizing F with
  | zero => exact ⟨fun z m => (contDiff_tw e).contDiffAt.comp _ (f.1 z m), by simpa only [Bdd, norm_tw] using f.2⟩
  | succ k h => exact ⟨h f.1, fun e' d => (h (f.2 (e' != e) d)).congr fun z _ => wirtinger_tw _ _ _ _⟩

end IsSymbolUpToOrder

@[fun_prop] def Sym (F : Pt ι n → ℂ) : Prop := ∀ k, IsSymbolUpToOrder k F

namespace Sym

lemma sm (f : Sym F) : IsSmoothFamily₂ F := (f 0).1
lemma bdd (f : Sym F) : Bdd F := (f 0).2
protected lemma der (f : Sym F) (e d) : Sym fun z => der e F z (field d z) := fun k => (f (k + 1)).2 e d
lemma congr (f : Sym F) (c : ∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) : Sym G := fun k => (f k).congr c
lemma index (c : ι → ℂ) (C : ℝ) (b : ∀ i, ‖c i‖ ≤ C) : Sym fun z : Pt ι n => c z.1 := fun _ => .index c C b
@[fun_prop] lemma const (c : ℂ) : Sym fun _ : Pt ι n => c := fun _ => .const c
@[fun_prop] lemma add (f : Sym F) (g : Sym G) : Sym fun z => F z + G z := fun k => (f k).add (g k)
@[fun_prop] lemma mul (f : Sym F) (g : Sym G) : Sym fun z => F z * G z := fun k => (f k).mul (g k)
@[fun_prop] lemma bar (f : Sym F) (e) : Sym fun z => tw e (F z) := fun k => (f k).bar e
@[fun_prop] lemma neg (f : Sym F) : Sym fun z => -F z := ((const (-1)).mul f).congr (by simp)
@[fun_prop] lemma sub (f : Sym F) (g : Sym G) : Sym fun z => F z - G z := f.add g.neg

@[fun_prop] lemma sum {κ : Type} (s : Finset κ) {F : κ → Pt ι n → ℂ} (f : ∀ a, Sym (F a)) :
    Sym fun z => ∑ a ∈ s, F a z := by
  classical induction s using Finset.induction with
  | empty => exact const 0
  | insert a s m h => simpa [m] using (f a).add h

@[fun_prop] lemma prod {κ : Type} (s : Finset κ) {F : κ → Pt ι n → ℂ} (f : ∀ a, Sym (F a)) :
    Sym fun z => ∏ a ∈ s, F a z := by
  classical induction s using Finset.induction with
  | empty => exact const 1
  | insert a s m h => simpa [m] using (f a).mul h

@[fun_prop] lemma pow (f : Sym F) (j : ℕ) : Sym fun z => F z ^ j := by simpa using prod (range j) fun _ => f

@[fun_prop] protected lemma ite (c : Prop) [Decidable c] (f : Sym F) (g : Sym G) :
    Sym fun z => if c then F z else G z := by split_ifs <;> assumption

lemma smooth (u : Sym F) {O : Set ℂ} (m : ∀ z : Pt ι n, z.2.1 ∈ dom n → F z ∈ O)
    (c : ∀ H, ∃ K ⊆ O, IsCompact K ∧ ∀ z, Within H z → F z ∈ K) {f : ℂ → ℂ}
    (s : ∀ t ∈ O, ContDiffAt ℝ ∞ f t) : Sym fun z => f (F z) := by
  intro k
  induction k generalizing f with
  | zero =>
    refine ⟨fun z h => (s _ (m z h)).comp z.2 (u.sm z h), fun H => ?_⟩
    obtain ⟨K, l, c, w⟩ := c H
    obtain ⟨C, b⟩ := c.exists_bound_of_continuousOn fun t h => (s t (l h)).continuousAt.continuousWithinAt
    exact ⟨C, fun z h => b _ (w z h)⟩
  | succ k h =>
    refine ⟨h s, fun e d => ?_⟩
    have (e e' : Bool) := ((u.der e' d).bar e k).mul (h fun t o => contDiffAt_wirtinger (s t o) e 1)
    refine ((this e false).add (this (!e) true)).congr fun z o => ?_
    simp only [← smul_eq_mul (tw _ _), ← wirtinger_smul_right]
    simp only [smul_eq_mul, mul_one]
    exact wirtinger_comp (u := fun y => F (z.1, y)) ((s _ (m z o)).differentiableAt (by simp)) (u.sm.diff o) _ _

lemma entire (u : Sym F) {f : ℂ → ℂ} (s : Differentiable ℂ f) : Sym fun z => f (F z) :=
  u.smooth (O := .univ) (by simp) (fun H => let ⟨C, b⟩ := u.bdd H
    ⟨_, Set.subset_univ _, isCompact_closedBall 0 C, fun z w => mem_closedBall_zero_iff.2 (b z w)⟩)
    fun _ _ => (s.contDiff.restrict_scalars ℝ).contDiffAt

end Sym

structure Pos (u : Pt ι n → ℝ) : Prop where
  sym : Sym fun z => (u z : ℂ)
  pos (z : Pt ι n) : z.2.1 ∈ dom n → 0 < u z
  low (H) : ∃ C, ∀ z, Within H z → 1 ≤ C * u z

lemma Pos.rpow {u : Pt ι n → ℝ} (h : Pos u) (a : ℝ) : Sym fun z => ((u z ^ a : ℝ) : ℂ) := by
  refine h.sym.smooth (O := {t | 0 < t.re}) (f := fun t => (t.re ^ a : ℝ)) h.pos (fun H => ?_) fun t o =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp t (Complex.reCLM.contDiff.contDiffAt.rpow_const_of_ne (ne_of_gt o))
  obtain ⟨C, c⟩ := h.low H; obtain ⟨D, d⟩ := h.sym.bdd H
  refine ⟨Metric.closedBall 0 D ∩ {t | 1 ≤ |C| * t.re}, fun t m => ?_,
    (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop)), fun z w =>
    ⟨mem_closedBall_zero_iff.2 (d z w), (c z w).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (h.pos z w.1.mem).le)⟩⟩
  exact pos_of_mul_pos_right (one_pos.trans_le m.2) (abs_nonneg C)

lemma Pos.inv {u : Pt ι n → ℝ} (h : Pos u) : Sym fun z => (u z : ℂ)⁻¹ := by
  simpa [Real.rpow_neg_one] using h.rpow (-1)

@[fun_prop] lemma sym_flat (a : Period n) : Sym fun z : Pt ι n => z.2.2 a := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => by fun_prop, fun H => ⟨H, fun z w => (norm_le_pi_norm _ a).trans w.2⟩⟩
  | succ k h => exact ⟨h, fun e d => (IsSymbolUpToOrder.const (if e then 0 else d.2.2 a)).congr fun z m =>
      wirtinger_of_affine_on_line (h.base.1.diff m) (fun _ => rfl) e⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

inductive Span (S : Set (Pt ι n → V)) : (Pt ι n → V) → Prop
  | mem {F : _} : F ∈ S → Span S F
  | zero : Span S fun _ => 0
  | add {F G : _} : Span S F → Span S G → Span S fun z => F z + G z
  | smul {c : _} {F : _} : Sym c → Span S F → Span S fun z => c z • F z
  | congr {F G : Pt ι n → V} : Span S F → (∀ z : Pt ι n, z.2.1 ∈ dom n → G z = F z) → Span S G

namespace Span

variable {S : Set (Pt ι n → V)} {F G : Pt ι n → V}

lemma neg (f : Span S F) : Span S fun z => -F z := (f.smul (.const (-1))).congr (by simp)

lemma sub (f : Span S F) (g : Span S G) : Span S fun z => F z - G z := (f.add g.neg).congr (by simp [sub_eq_add_neg])

lemma sum {κ} (s : Finset κ) {F : κ → Pt ι n → V} (f : ∀ a, Span S (F a)) : Span S fun z => ∑ a ∈ s, F a z := by
  classical induction s using Finset.induction with
  | empty => exact zero
  | insert a s m h => simpa [m] using (f a).add h

lemma map {U : Type} [AddCommGroup U] [Module ℂ U] {T : Set (Pt ι n → U)} (f : Span S F) (e) (L : Pt ι n → V → U)
    (a : ∀ z u v, L z (u + v) = L z u + L z v) (s : ∀ z (c : ℂ) u, L z (c • u) = tw e c • L z u)
    (g : ∀ F ∈ S, Span T fun z => L z (F z)) : Span T fun z => L z (F z) := by
  induction f with
  | mem m => exact g _ m
  | zero => exact zero.congr fun z _ => by simpa using s z 0 0
  | add _ _ f g => exact (f.add g).congr fun _ _ => a ..
  | smul c _ f => exact (f.smul (c.bar e)).congr fun _ _ => s ..
  | congr _ c f => exact f.congr fun z m => by rw [c z m]

lemma trans {T} (f : Span S F) (g : ∀ F ∈ S, Span T F) : Span T F :=
  f.map false (fun _ u => u) (fun _ _ _ => rfl) (fun _ _ _ => rfl) g

lemma sym {S : Set (Pt ι n → ℂ)} {F} (f : Span S F) (g : ∀ F ∈ S, Sym F) : Sym F := by
  induction f with
  | mem m => exact g _ m
  | zero => exact .const 0
  | add _ _ f g => exact f.add g
  | smul c _ f => exact c.mul f
  | congr _ c f => exact f.congr c

lemma sm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {S : Set (Pt ι n → V)} {F} (f : Span S F)
    (g : ∀ F ∈ S, IsSmoothFamily₂ F) : IsSmoothFamily₂ F := by
  induction f with
  | mem m => exact g _ m
  | zero => exact fun _ _ => contDiffAt_const
  | add _ _ f g => exact fun z m => (f z m).add (g z m)
  | smul c _ f => exact fun z m => (c.sm z m).smul (f z m)
  | congr _ c f => exact f.congr c

end Span

end FormsAsCovers.Infinity.Tail
