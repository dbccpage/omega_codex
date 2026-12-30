import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Defs

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Index

variable {I : Index} {X Y Z W : Type*} [Plots I X] [Plots I Y] [Plots I Z] [Plots I W] {A B C J : I → Type}

@[fun_prop] theorem internal_id : Internal fun x : X => x := ⟨id⟩
@[fun_prop] theorem internal_const (y : Y) : Internal fun _ : X => y := ⟨fun _ => Plots.const y⟩

@[fun_prop] theorem Internal.comp {g : Y → Z} {f : X → Y} (hg : Internal g) (hf : Internal f) : Internal fun x => g (f x) :=
  ⟨fun h => hg.plot (hf.plot h)⟩

@[fun_prop] theorem Internal.prodMk {f : X → Y} {g : X → Z} (hf : Internal f) (hg : Internal g) :
    Internal fun x => (f x, g x) := ⟨fun h => ⟨hf.plot h, hg.plot h⟩⟩

@[fun_prop] theorem Internal.fst {f : X → Y × Z} (hf : Internal f) : Internal fun x => (f x).1 := ⟨fun h => (hf.plot h).1⟩
@[fun_prop] theorem Internal.snd {f : X → Y × Z} (hf : Internal f) : Internal fun x => (f x).2 := ⟨fun h => (hf.plot h).2⟩

theorem Internal.comp₂ {F : Y × Z → W} {f : X → Y} {g : X → Z} (hF : Internal F) (hf : Internal f) (hg : Internal g) :
    Internal fun x => F (f x, g x) := hF.comp (hf.prodMk hg)

@[fun_prop] theorem Internal.subtype_val {P : Y → Prop} {f : X → Subtype P} (hf : Internal f) : Internal fun x => (f x).1 :=
  ⟨fun h => hf.plot h⟩

@[fun_prop] theorem Internal.subtype_mk {P : Y → Prop} {f : X → Y} (hf : Internal f) (h : ∀ x, P (f x)) :
    Internal fun x => (⟨f x, h x⟩ : Subtype P) := ⟨fun h => hf.plot h⟩

theorem Internal.isPlot {f : I.Seq J → X} (hf : Internal f) : IsPlot f :=
  hf.plot (p := fun j => j) ⟨fun _ j => j, fun _ => .of_forall fun _ => rfl⟩

theorem Plots.IsPlot.internal {f : I.Seq J → X} (hf : IsPlot f) : Internal f := ⟨fun ⟨φ, e⟩ => Plots.comp φ e hf⟩

theorem Internal.of_seq {f : X → Y} (h : ∀ {J} (p : I.Seq J → X), Internal p → Internal fun j => f (p j)) : Internal f :=
  ⟨fun k => (h _ k.internal).isPlot⟩

theorem Internal.congr {f g : X → Y} (hf : Internal f) (e : ∀ x, f x = g x) : Internal g := funext e ▸ hf

structure Indexed (f : X → ∀ i, A i) : Prop where
  plot {J : I → Type} {p : I.Seq J → X} : IsPlot p → ∃ g : ∀ i, J i → A i, ∀ j : I.Seq J, ∀ᶠ i in I.𝒰, f (p j) i = g i (j i)

theorem Internal.indexed {f : X → I.Seq A} (h : Internal f) : Indexed (A := A) f := ⟨h.plot⟩
theorem indexed_id : Indexed (X := I.Seq A) (A := A) fun x => x := internal_id.indexed
theorem indexed_const (a : ∀ i, A i) : Indexed fun _ : X => a := ⟨fun _ => ⟨fun i _ => a i, fun _ => .of_forall fun _ => rfl⟩⟩
theorem Exact.indexed {f : X → I.K} (h : Exact f) : Indexed fun x => (f x).out := ⟨h.out.plot⟩

namespace Indexed
variable {f : X → ∀ i, A i} {g : X → ∀ i, B i}

theorem internal (h : Indexed f) : Internal (Y := I.Seq A) f := ⟨h.plot⟩
theorem comp (h : Indexed f) {k : Y → X} (hk : Internal k) : Indexed fun y => f (k y) := ⟨fun p => h.plot (hk.plot p)⟩

theorem map (h : Indexed f) (φ : ∀ i, A i → B i) : Indexed fun x i => φ i (f x i) :=
  ⟨fun p => let ⟨g, e⟩ := h.plot p; ⟨fun i j => φ i (g i j), fun j => (e j).mono fun i => congrArg (φ i)⟩⟩

theorem pair (h : Indexed f) (k : Indexed g) : Indexed fun x i => (f x i, g x i) :=
  ⟨fun p => let ⟨a, e⟩ := h.plot p; let ⟨b, e'⟩ := k.plot p
    ⟨fun i j => (a i j, b i j), fun j => ((e j).and (e' j)).mono fun _ h => Prod.ext h.1 h.2⟩⟩

theorem map₂ (h : Indexed f) (k : Indexed g) (φ : ∀ i, A i → B i → C i) : Indexed fun x i => φ i (f x i) (g x i) :=
  (h.pair k).map fun i z => φ i z.1 z.2

theorem congr (h : Indexed f) {f' : X → ∀ i, A i} (e : ∀ x, ∀ᶠ i in I.𝒰, f' x i = f x i) : Indexed f' :=
  ⟨fun p => (h.plot p).imp fun _ k j => ((e _).and (k j)).mono fun _ h => h.1.trans h.2⟩

theorem internal_of_is {f : X → I → ℝ} {a : X → I.K} (h : Indexed f) (e : ∀ x, I.IsTameRepresentative (f x) (a x)) : Internal a :=
  ⟨fun p => (h.plot p).imp fun _ k j => (e _).congr (k j)⟩

theorem exact {f : X → I → ℝ} {a : X → I.K} (h : Indexed f) (e : ∀ x, ∀ᶠ i in I.𝒰, (a x).out i = f x i) : Exact a :=
  ⟨(h.congr e).internal⟩

theorem internalSet {f : X → I → Prop} {P : X → Prop} (h : Indexed f) (e : ∀ x, P x ↔ ∀ᶠ i in I.𝒰, f x i) : InternalSet P :=
  ⟨fun p => (h.plot p).imp fun _ k j => (e _).trans (eventually_congr ((k j).mono fun _ => Eq.to_iff))⟩

end Indexed

section
variable {P Q : X → Prop}

@[fun_prop] theorem internalSet_const (P : Prop) : InternalSet fun _ : X => P :=
  (indexed_const fun _ => P).internalSet fun _ => eventually_const.symm

@[fun_prop] theorem InternalSet.comp {P : Y → Prop} {f : X → Y} (h : InternalSet P) (hf : Internal f) :
    InternalSet fun x => P (f x) := ⟨fun p => h.plot (hf.plot p)⟩
theorem InternalSet.congr (h : InternalSet P) (e : ∀ x, P x ↔ Q x) : InternalSet Q := (funext fun x => propext (e x) : P = Q) ▸ h

@[fun_prop] theorem InternalSet.not (h : InternalSet P) : InternalSet fun x => ¬P x :=
  ⟨fun p => let ⟨R, e⟩ := h.plot p; ⟨fun i j => ¬R i j, fun j => (e j).not.trans Ultrafilter.eventually_not.symm⟩⟩

@[fun_prop] theorem InternalSet.and (h : InternalSet P) (k : InternalSet Q) : InternalSet fun x => P x ∧ Q x :=
  ⟨fun p => let ⟨R, e⟩ := h.plot p; let ⟨S, e'⟩ := k.plot p
    ⟨fun i j => R i j ∧ S i j, fun j => ((e j).and (e' j)).trans eventually_and.symm⟩⟩

@[fun_prop] theorem InternalSet.or (h : InternalSet P) (k : InternalSet Q) : InternalSet fun x => P x ∨ Q x :=
  (h.not.and k.not).not.congr fun _ => or_iff_not_and_not.symm

theorem InternalSet.imp (h : InternalSet P) (k : InternalSet Q) : InternalSet fun x => P x → Q x :=
  (h.not.or k).congr fun _ => imp_iff_not_or.symm

class Glues (Y : Type*) [Plots I Y] : Prop where
  plot {J : I → Type} (Q : ∀ i, J i → Prop) {f g k : I.Seq J → Y} : IsPlot f → IsPlot g →
    (∀ j : I.Seq J, (∀ᶠ i in I.𝒰, Q i (j i)) → k j = f j) → (∀ j : I.Seq J, (∀ᶠ i in I.𝒰, ¬Q i (j i)) → k j = g j) → IsPlot k

theorem Glues.induced [Glues Y] {V : Type*} (f : V → Y) : @Glues I V (.induced f) :=
  letI := Plots.induced f
  ⟨fun Q _ _ _ a b c d => Glues.plot (Y := Y) Q a b (fun j h => congrArg f (c j h)) fun j h => congrArg f (d j h)⟩

instance instGluesSeq : Glues (I.Seq A) := by
  classical
  refine ⟨fun Q f g k ⟨a, e⟩ ⟨b, e'⟩ c d => ⟨fun i j => if Q i j then a i j else b i j, fun j => ?_⟩⟩
  rcases I.𝒰.em fun i => Q i (j i) with h | h
  · exact c j h ▸ ((e j).and h).mono fun i k => by simp [k]
  · exact d j h ▸ ((e' j).and h).mono fun i k => by simp [k]

instance instGluesK : Glues I.K := by
  classical
  refine ⟨fun Q f g k ⟨a, e⟩ ⟨b, e'⟩ c d => ⟨fun i j => if Q i j then a i j else b i j, fun j => ?_⟩⟩
  rcases I.𝒰.em fun i => Q i (j i) with h | h
  · exact c j h ▸ (e j).congr (h.mono fun i k => by simp [k])
  · exact d j h ▸ (e' j).congr (h.mono fun i k => by simp [k])

instance instGluesProd [Glues Y] [Glues Z] : Glues (Y × Z) :=
  ⟨fun Q _ _ _ a b c d => ⟨Glues.plot Q a.1 b.1 (fun j h => congrArg _ (c j h)) fun j h => congrArg _ (d j h),
    Glues.plot Q a.2 b.2 (fun j h => congrArg _ (c j h)) fun j h => congrArg _ (d j h)⟩⟩

instance : Glues I.N := .induced N.val
instance : Glues I.Z := .induced (Y := I.Seq fun _ => ℤ) Index.Z.out
instance : Glues I.P := .induced Index.P.val

@[fun_prop] theorem Internal.ite [Glues Y] [DecidablePred P] {f g : X → Y} (h : InternalSet P) (hf : Internal f)
    (hg : Internal g) : Internal fun x => if P x then f x else g x :=
  ⟨fun p => let ⟨Q, e⟩ := h.plot p; Glues.plot Q (hf.plot p) (hg.plot p) (fun j k => by simp [(e j).2 k])
    fun j k => by simp [(e j).not.2 (Ultrafilter.eventually_not.1 k)]⟩

end

variable {f g : X → I.K}

@[fun_prop] theorem exact_const (a : I.K) : Exact fun _ : X => a := ⟨internal_const _⟩

namespace Exact

@[fun_prop] theorem comp {f : Y → I.K} {k : X → Y} (h : Exact f) (hk : Internal k) : Exact fun x => f (k x) := ⟨h.out.comp hk⟩
@[fun_prop] theorem internal (h : Exact f) : Internal f := h.indexed.internal_of_is fun x => (f x).is_out
theorem congr (h : Exact f) (e : ∀ x, f x = g x) : Exact g := funext e ▸ h

@[fun_prop] theorem add (h : Exact f) (k : Exact g) : Exact fun x => f x + g x :=
  (h.indexed.map₂ k.indexed fun _ a b => a + b).exact fun _ => K.out_add _ _

@[fun_prop] theorem sub (h : Exact f) (k : Exact g) : Exact fun x => f x - g x :=
  (h.indexed.map₂ k.indexed fun _ a b => a - b).exact fun _ => K.out_sub _ _

@[fun_prop] theorem mul (h : Exact f) (k : Exact g) : Exact fun x => f x * g x :=
  (h.indexed.map₂ k.indexed fun _ a b => a * b).exact fun _ => K.out_mul _ _

@[fun_prop] theorem div (h : Exact f) (k : Exact g) : Exact fun x => f x / g x :=
  (h.indexed.map₂ k.indexed fun _ a b => a / b).exact fun _ => K.out_div _ _

@[fun_prop] theorem neg (h : Exact f) : Exact fun x => -f x := ((exact_const 0).sub h).congr fun _ => zero_sub _
@[fun_prop] theorem inv (h : Exact f) : Exact fun x => (f x)⁻¹ := ((exact_const 1).div h).congr fun _ => one_div _

@[fun_prop] theorem pow (h : Exact f) (n : ℕ) : Exact fun x => f x ^ n := by
  induction n with
  | zero => simpa using exact_const 1
  | succ n k => simpa only [pow_succ] using k.mul h

@[fun_prop] theorem le (h : Exact f) (k : Exact g) : InternalSet fun x => f x ≤ g x :=
  (h.indexed.map₂ k.indexed fun _ a b => a ≤ b).internalSet fun _ => K.le_iff_out

@[fun_prop] theorem lt (h : Exact f) (k : Exact g) : InternalSet fun x => f x < g x := (k.le h).not.congr fun _ => not_le

@[fun_prop] theorem eq (h : Exact f) (k : Exact g) : InternalSet fun x => f x = g x :=
  ((h.le k).and (k.le h)).congr fun _ => le_antisymm_iff.symm

@[fun_prop] protected theorem ite {P : X → Prop} [DecidablePred P] (s : InternalSet P) (h : Exact f) (k : Exact g) :
    Exact fun x => if P x then f x else g x :=
  ⟨(Internal.ite s h.out k.out).congr fun _ => (apply_ite K.out ..).symm⟩

@[fun_prop] protected theorem max (h : Exact f) (k : Exact g) : Exact fun x => max (f x) (g x) :=
  (Exact.ite (h.le k) k h).congr fun _ => (max_def _ _).symm

@[fun_prop] protected theorem min (h : Exact f) (k : Exact g) : Exact fun x => min (f x) (g x) :=
  (Exact.ite (h.le k) h k).congr fun _ => (min_def _ _).symm

@[fun_prop] protected theorem abs (h : Exact f) : Exact fun x => |f x| := h.max h.neg

end Exact

namespace Internal

theorem lift₂ {a : X → I.K} (h : Internal f) (k : Internal g) (φ : I → ℝ → ℝ → ℝ)
    (e : ∀ x u v, I.IsTameRepresentative u (f x) → I.IsTameRepresentative v (g x) → I.IsTameRepresentative (fun i => φ i (u i) (v i)) (a x)) : Internal a :=
  ⟨fun p => let ⟨u, s⟩ := h.plot p; let ⟨v, t⟩ := k.plot p; ⟨fun i j => φ i (u i j) (v i j), fun j => e _ _ _ (s j) (t j)⟩⟩

theorem lift (h : Internal f) (φ : I → ℝ → ℝ) (e : ∀ x u, I.IsTameRepresentative u (f x) → I.IsTameRepresentative (fun i => φ i (u i)) (g x)) : Internal g :=
  h.lift₂ h (fun i a _ => φ i a) fun x u _ s _ => e x u s

@[fun_prop] theorem add (h : Internal f) (k : Internal g) : Internal fun x => f x + g x :=
  h.lift₂ k (fun _ a b => a + b) fun _ _ _ => IsTameRepresentative.add

@[fun_prop] theorem mul (h : Internal f) (k : Internal g) : Internal fun x => f x * g x :=
  h.lift₂ k (fun _ a b => a * b) fun _ _ _ => IsTameRepresentative.mul

@[fun_prop] theorem neg (h : Internal f) : Internal fun x => -f x := h.lift (fun _ a => -a) fun _ _ => IsTameRepresentative.neg

@[fun_prop] theorem sub (h : Internal f) (k : Internal g) : Internal fun x => f x - g x :=
  h.lift₂ k (fun _ a b => a - b) fun _ _ _ => IsTameRepresentative.sub

@[fun_prop] theorem pow (h : Internal f) (n : ℕ) : Internal fun x => f x ^ n := h.lift (fun _ a => a ^ n) fun _ _ s => s.pow n

@[fun_prop] protected theorem max (h : Internal f) (k : Internal g) : Internal fun x => max (f x) (g x) :=
  h.lift₂ k (fun _ => max) fun _ _ _ => IsTameRepresentative.max

@[fun_prop] protected theorem min (h : Internal f) (k : Internal g) : Internal fun x => min (f x) (g x) :=
  h.lift₂ k (fun _ => min) fun _ _ _ => IsTameRepresentative.min

@[fun_prop] protected theorem abs (h : Internal f) : Internal fun x => |f x| := h.max h.neg
@[fun_prop] theorem sqrt (h : Internal f) : Internal fun x => (f x).sqrt := h.lift (fun _ => Real.sqrt) fun _ _ => IsTameRepresentative.sqrt

@[fun_prop] theorem div (h : Internal f) (k : Exact g) : Internal fun x => f x / g x :=
  (h.mul k.inv.internal).congr fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem inv (h : Exact f) : Internal fun x => (f x)⁻¹ := h.inv.internal

@[fun_prop] theorem log (h : Exact f) : Internal fun x => (f x).log :=
  (h.indexed.map fun _ => Real.log).internal_of_is fun _ => K.is_log _

theorem inv₀ (h : Internal f) (ne : ∀ x, f x ≠ 0) : Internal fun x => (f x)⁻¹ := h.lift (fun _ a => a⁻¹) fun x _ s => s.inv (ne x)

theorem div₀ (h : Internal f) (k : Internal g) (ne : ∀ x, g x ≠ 0) : Internal fun x => f x / g x :=
  (h.mul (k.inv₀ ne)).congr fun _ => (div_eq_mul_inv _ _).symm

theorem log₀ (h : Internal f) (pos : ∀ x, 0 < f x) : Internal fun x => (f x).log :=
  h.lift (fun _ => Real.log) fun x _ s => s.log (pos x)

theorem exp (h : Internal f) (le : ∀ x (n : ℕ), n * f x ≤ I.logU) : Internal fun x => (f x).exp :=
  h.lift (fun _ => Real.exp) fun x _ s => s.exp (le x)

@[fun_prop] theorem finset_sum {ι : Type*} (S : Finset ι) {f : ι → X → I.K} (h : ∀ k ∈ S, Internal (f k)) :
    Internal fun x => ∑ k ∈ S, f k x := by
  induction S using Finset.cons_induction with
  | empty => simpa using internal_const 0
  | cons k S n e => simpa only [Finset.sum_cons] using (h k (by simp)).add (e fun k m => h k (by simp [m]))

end Internal
end FiniteCoverTheory.DivisibilityMarkings
