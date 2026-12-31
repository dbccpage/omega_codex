import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.InternalFunctions

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Index

variable {I : Index} {X : Type*} [Plots I X]

namespace Index.N
variable {m n : I.N}

@[simp, norm_cast] theorem val_zero : (0 : I.N).val = 0 := rfl
@[simp, norm_cast] theorem val_one : (1 : I.N).val = 1 := rfl
@[simp, norm_cast] theorem val_natCast (k : ℕ) : (k : I.N).val = k := rfl
@[simp, norm_cast] theorem val_ofNat (k : ℕ) [k.AtLeastTwo] : (ofNat(k) : I.N).val = ofNat(k) := rfl
@[simp, norm_cast] theorem val_add (m n : I.N) : (m + n).val = m.val + n.val := rfl
@[simp, norm_cast] theorem val_mul (m n : I.N) : (m * n).val = m.val * n.val := rfl
@[simp, norm_cast] theorem val_pow (n : I.N) (k : ℕ) : (n ^ k).val = n.val ^ k := rfl
@[simp, norm_cast] theorem val_le : m.val ≤ n.val ↔ m ≤ n := .rfl
@[simp, norm_cast] theorem val_lt : m.val < n.val ↔ m < n := .rfl
@[simp, norm_cast] theorem val_inj : m.val = n.val ↔ m = n := Subtype.val_inj
@[simp] theorem val_pos : 0 < n.val ↔ 0 < n := .rfl
@[simp, bound] theorem val_nonneg (n : I.N) : 0 ≤ n.val := I.is_zero.le n.is_out (by simp)
@[gcongr] theorem val_mono (h : m ≤ n) : m.val ≤ n.val := h

def mk (n : I → ℕ) (h : I.Tame fun i => n i) : I.N := (⟨I.st fun i => n i, n, h.is⟩ : I.nats)

theorem is_mk {k : I → ℕ} (h) : I.IsTameRepresentative (fun i => k i) (mk k h).val := h.is

theorem out_of_is {k : I → ℕ} (h : I.IsTameRepresentative (fun i => k i) n.val) : ∀ᶠ i in I.𝒰, n.out i = k i :=
  ((K.out_of_nat n.is_out).and (K.out_of_nat h)).mono fun _ e => Nat.cast_injective (e.1.symm.trans e.2)

theorem out_mk {k : I → ℕ} (h) : ∀ᶠ i in I.𝒰, (mk k h).out i = k i := out_of_is h.is
theorem out_val (n : I.N) : ∀ᶠ i in I.𝒰, n.val.out i = n.out i := K.out_of_nat n.is_out
theorem out_natCast (I : Index) (k : ℕ) : ∀ᶠ i in I.𝒰, (k : I.N).out i = k := out_of_is (I.is_natCast k)
theorem out_zero (I : Index) : ∀ᶠ i in I.𝒰, (0 : I.N).out i = 0 := by simpa using out_natCast I 0
theorem out_one (I : Index) : ∀ᶠ i in I.𝒰, (1 : I.N).out i = 1 := by simpa using out_natCast I 1
theorem out_add (m n : I.N) : ∀ᶠ i in I.𝒰, (m + n).out i = m.out i + n.out i := out_of_is (by simpa using m.is_out.add n.is_out)
theorem out_succ (n : I.N) : ∀ᶠ i in I.𝒰, (n + 1).out i = n.out i + 1 := out_of_is (by simpa using n.is_out.add I.is_one)
theorem out_mul (m n : I.N) : ∀ᶠ i in I.𝒰, (m * n).out i = m.out i * n.out i := out_of_is (by simpa using m.is_out.mul n.is_out)

theorem le_iff_out : m ≤ n ↔ ∀ᶠ i in I.𝒰, m.out i ≤ n.out i :=
  val_le.symm.trans <| K.le_iff_out.trans <| eventually_congr <| (m.out_val.and n.out_val).mono fun _ e => by simp [e]

theorem lt_iff_out : m < n ↔ ∀ᶠ i in I.𝒰, m.out i < n.out i := by
  simp only [← not_le, le_iff_out, Ultrafilter.eventually_not]

theorem eq_iff_out : m = n ↔ ∀ᶠ i in I.𝒰, m.out i = n.out i := by
  simp only [le_antisymm_iff, le_iff_out, eventually_and]

theorem out_pos (h : 0 < n) : ∀ᶠ i in I.𝒰, 0 < n.out i := by simpa using n.is_out.eventually_pos h

theorem add_one_le_iff : m + 1 ≤ n ↔ m < n := by
  rw [le_iff_out, lt_iff_out]
  exact eventually_congr (m.out_succ.mono fun _ e => by omega)

theorem lt_add_one_iff : m < n + 1 ↔ m ≤ n := by rw [← not_le, add_one_le_iff, not_lt]
theorem val_add_one_le (h : m < n) : m.val + 1 ≤ n.val := add_one_le_iff.2 h
theorem one_le_val (h : 0 < n) : 1 ≤ n.val := by simpa using val_add_one_le h

theorem is_sub (m n : I.N) : I.IsTameRepresentative (fun i => (m.out i - n.out i : ℕ)) (max (m.val - n.val) 0) :=
  ((m.is_out.sub n.is_out).max I.is_zero).congr <| .of_forall fun i => by
    rcases le_total (m.out i) (n.out i) with h | h <;> simp [h]

instance instSub : Sub I.N := ⟨fun m n => (⟨_, _, is_sub m n⟩ : I.nats)⟩

theorem val_sub' (m n : I.N) : (m - n).val = max (m.val - n.val) 0 := rfl

@[simp, norm_cast] theorem val_sub (h : n ≤ m) : (m - n).val = m.val - n.val := max_eq_left (sub_nonneg.2 h)
theorem out_sub (m n : I.N) : ∀ᶠ i in I.𝒰, (m - n).out i = m.out i - n.out i := out_of_is (is_sub m n)

instance instOrderedSub : OrderedSub I.N := ⟨fun a b c => by rw [← val_le, ← val_le, val_sub']; simp⟩

instance instCanonical : CanonicallyOrderedAdd I.N where
  exists_add_of_le {a b} h := ⟨b - a, val_inj.1 (by simp [h])⟩
  le_self_add _ _ := val_le.1 (by simp)
  le_add_self _ _ := val_le.1 (by simp)

end Index.N

namespace Index.K
variable {a : I.K} {n : I.N}

def floor (a : I.K) : I.N := .mk _ a.is_out.tame.floor
def ceil (a : I.K) : I.N := .mk _ a.is_out.tame.ceil

theorem is_floor (a : I.K) : I.IsTameRepresentative (fun i => ⌊a.out i⌋₊) a.floor.val := N.is_mk _
theorem is_ceil (a : I.K) : I.IsTameRepresentative (fun i => ⌈a.out i⌉₊) a.ceil.val := N.is_mk _

theorem floor_le (h : 0 ≤ a) : a.floor.val ≤ a := a.is_floor.le a.is_out ((out_nonneg h).mono fun _ => Nat.floor_le)

theorem lt_floor_add_one (a : I.K) : a < a.floor.val + 1 := lt_iff_out.2 <| by
  filter_upwards [out_add a.floor.val 1, out_one I, out_of_nat a.is_floor] with i x y z
  rw [x, y, z]
  exact Nat.lt_floor_add_one _

theorem le_ceil (a : I.K) : a ≤ a.ceil.val := a.is_out.le a.is_ceil (.of_forall fun _ => Nat.le_ceil _)

theorem ceil_lt_add_one (h : 0 ≤ a) : a.ceil.val < a + 1 := lt_iff_out.2 <| by
  filter_upwards [out_add a 1, out_one I, out_of_nat a.is_ceil, out_nonneg h] with i x y z p
  rw [x, y, z]
  exact Nat.ceil_lt_add_one p

theorem le_floor_iff (h : 0 ≤ a) : n ≤ a.floor ↔ n.val ≤ a :=
  ⟨fun k => (N.val_mono k).trans (floor_le h), fun k => N.lt_add_one_iff.1 (N.val_lt.1 (k.trans_lt a.lt_floor_add_one))⟩

theorem ceil_le_iff : a.ceil ≤ n ↔ a ≤ n.val := by
  refine ⟨fun k => a.le_ceil.trans k, fun k => N.val_le.1 (a.is_ceil.le n.is_out ?_)⟩
  filter_upwards [le_iff_out.1 k, n.out_val] with i le e using Nat.cast_le.2 (Nat.ceil_le.2 (e ▸ le))

theorem ceil_pos (h : 0 < a) : 0 < a.ceil := N.val_pos.1 (h.trans_le a.le_ceil)

end Index.K

variable {f g : X → I.N}

theorem Internal.indexedN (h : Internal f) : Indexed fun x => (f x).out := by
  refine ⟨fun {_ p} k => ?_⟩
  obtain ⟨r, e⟩ := h.plot k
  refine ⟨fun i j => ⌊r i j + 1 / 2⌋₊, fun j => ?_⟩
  filter_upwards [((e j).tiny_sub (f (p j)).is_out).eventually_lt one_half_pos] with i lt
  obtain ⟨a, b⟩ := abs_lt.1 lt
  exact (Nat.floor_eq_on_Ico _ _ ⟨by linarith, by linarith⟩).symm

theorem Indexed.internalN {k : X → I → ℕ} (h : Indexed k) (e : ∀ x, ∀ᶠ i in I.𝒰, (f x).out i = k x i) : Internal f :=
  ⟨fun p => (((h.congr e).map fun _ n => (n : ℝ)).internal_of_is fun x => (f x).is_out).plot p⟩

@[fun_prop] theorem Exact.natVal (h : Internal f) : Exact fun x => (f x).val :=
  (h.indexedN.map fun _ n => (n : ℝ)).exact fun x => (f x).out_val

namespace Internal

@[fun_prop] theorem natVal (h : Internal f) : Internal fun x => (f x).val := ⟨fun p => h.plot p⟩
theorem of_natVal (h : Internal fun x => (f x).val) : Internal f := ⟨fun p => h.plot p⟩
@[fun_prop] theorem nat_add (h : Internal f) (k : Internal g) : Internal fun x => f x + g x := (h.natVal.add k.natVal).of_natVal
@[fun_prop] theorem nat_mul (h : Internal f) (k : Internal g) : Internal fun x => f x * g x := (h.natVal.mul k.natVal).of_natVal

@[fun_prop] theorem nat_sub (h : Internal f) (k : Internal g) : Internal fun x => f x - g x :=
  ((h.natVal.sub k.natVal).max (internal_const 0)).of_natVal

@[fun_prop] theorem nat_le (h : Internal f) (k : Internal g) : InternalSet fun x => f x ≤ g x := (Exact.natVal h).le (.natVal k)
@[fun_prop] theorem nat_lt (h : Internal f) (k : Internal g) : InternalSet fun x => f x < g x := (Exact.natVal h).lt (.natVal k)

@[fun_prop] theorem nat_min (h : Internal f) (k : Internal g) : Internal fun x => min (f x) (g x) :=
  (Internal.ite (h.nat_le k) h k).congr fun _ => (min_def _ _).symm

@[fun_prop] theorem nat_max (h : Internal f) (k : Internal g) : Internal fun x => max (f x) (g x) :=
  (Internal.ite (h.nat_le k) k h).congr fun _ => (max_def _ _).symm

@[fun_prop] theorem floor {f : X → I.K} (h : Exact f) : Internal fun x => (f x).floor :=
  (h.indexed.map fun _ a => ⌊a⌋₊).internalN fun _ => N.out_mk _

@[fun_prop] theorem ceil {f : X → I.K} (h : Exact f) : Internal fun x => (f x).ceil :=
  (h.indexed.map fun _ a => ⌈a⌉₊).internalN fun _ => N.out_mk _

end Internal

class Discrete (X : Type*) [Plots I X] : Prop where
  out : ∃ (A : I → Type) (o : X → ∀ i, A i), Indexed o ∧ ∀ x y, (∀ᶠ i in I.𝒰, o x i = o y i) → x = y

instance instDiscreteN : Discrete I.N := ⟨_, _, internal_id.indexedN, fun _ _ => N.eq_iff_out.2⟩

instance instDiscreteProd {Y : Type*} [Plots I Y] [Discrete X] [Discrete Y] : Discrete (X × Y) := by
  obtain ⟨_, _, a, e⟩ := Discrete.out (I := I) (X := X)
  obtain ⟨_, _, b, e'⟩ := Discrete.out (I := I) (X := Y)
  exact ⟨_, _, (a.comp internal_id.fst).pair (b.comp internal_id.snd), fun x y h =>
    Prod.ext (e _ _ (h.mono fun _ => congrArg Prod.fst)) (e' _ _ (h.mono fun _ => congrArg Prod.snd))⟩

@[fun_prop] theorem Internal.eq {Y : Type*} [Plots I Y] [Discrete Y] {f g : X → Y} (h : Internal f) (k : Internal g) :
    InternalSet fun x => f x = g x :=
  let ⟨_, _, a, e⟩ := Discrete.out (I := I) (X := Y)
  ((a.comp h).map₂ (a.comp k) fun _ => Eq).internalSet fun _ => ⟨fun h => by simp [h], e _ _⟩

@[fun_prop] theorem Internal.ne {Y : Type*} [Plots I Y] [Discrete Y] {f g : X → Y} (h : Internal f) (k : Internal g) :
    InternalSet fun x => f x ≠ g x := (h.eq k).not

def Index.N.clip (n : I.N) (k : I → ℕ) : I.N := .mk (fun i => min (k i) (n.out i)) (n.tame_of_le (by simp))

theorem Index.N.eventually_out_clip_eq {n : I.N} {k : I → ℕ} (h : ∀ᶠ i in I.𝒰, k i ≤ n.out i) : ∀ᶠ i in I.𝒰, (n.clip k).out i = k i :=
  ((N.out_mk _).and h).mono fun _ e => e.1.trans (min_eq_left e.2)

theorem Index.N.clip_out_of_le {m n : I.N} (h : m ≤ n) : n.clip m.out = m := N.eq_iff_out.2 (N.eventually_out_clip_eq (N.le_iff_out.1 h))

theorem Internal.clip {k : X → I → ℕ} (h : Internal f) (hk : Indexed k) : Internal fun x => (f x).clip (k x) :=
  (hk.map₂ h.indexedN fun _ => min).internalN fun _ => N.out_mk _

theorem Index.N.eventually_exists (n : I.N) {Q : I → ℕ → Prop} :
    (∀ᶠ i in I.𝒰, ∃ k < n.out i, Q i k) ↔ ∃ j < n, ∀ᶠ i in I.𝒰, Q i (j.out i) := by
  refine ⟨fun h => ?_, fun ⟨j, lt, h⟩ => ((N.lt_iff_out.1 lt).and h).mono fun _ k => ⟨_, k⟩⟩
  obtain ⟨k, h⟩ := h.choice
  use n.clip k
  rw [N.lt_iff_out, ← eventually_and]
  filter_upwards [h, N.eventually_out_clip_eq (h.mono fun _ k => k.1.le)] with i a e using e ▸ a

theorem Index.N.eventually_forall (n : I.N) {Q : I → ℕ → Prop} :
    (∀ᶠ i in I.𝒰, ∀ k < n.out i, Q i k) ↔ ∀ j < n, ∀ᶠ i in I.𝒰, Q i (j.out i) := by
  simpa only [not_exists, not_and, ← Ultrafilter.eventually_not, not_not] using (n.eventually_exists (Q := (¬Q · ·))).not

theorem Internal.plot_below (hf : Internal f) {J} {p : I.Seq J → X} (h : IsPlot p) :
    ∃ q : (I.Seq fun i => J i × ℕ) → X × I.N, IsPlot q ∧ ∀ j : I.Seq J, ∀ k ≤ f (p j), (q fun i => (j i, k.out i)) = (p j, k) := by
  have a := h.internal.comp (indexed_id.map fun i (z : J i × ℕ) => z.1).internal
  exact ⟨_, (a.prodMk ((hf.comp a).clip (indexed_id.map fun i (z : J i × ℕ) => z.2))).isPlot,
    fun j k le => Prod.ext rfl (N.clip_out_of_le le)⟩

theorem InternalSet.forall_lt {P : X → I.N → Prop} (h : InternalSet fun z : X × I.N => P z.1 z.2) (hf : Internal f) :
    InternalSet fun x => ∀ j < f x, P x j := by
  refine ⟨fun {_ p} k => ?_⟩
  obtain ⟨q, hq, e⟩ := hf.plot_below k
  obtain ⟨Q, s⟩ := h.plot hq
  obtain ⟨n, t⟩ := hf.indexedN.plot k
  refine ⟨fun i j => ∀ k < n i j, Q i (j, k), fun j => Iff.trans ?_
    (((f (p j)).eventually_forall (Q := fun i k => Q i (j i, k))).symm.trans (eventually_congr ((t j).mono fun i e => by rw [e])))⟩
  exact forall₂_congr fun k lt => by simpa only [e j k lt.le] using s fun i => (j i, k.out i)

theorem InternalSet.exists_lt {P : X → I.N → Prop} (h : InternalSet fun z : X × I.N => P z.1 z.2) (hf : Internal f) :
    InternalSet fun x => ∃ j < f x, P x j :=
  (InternalSet.forall_lt (P := (¬P · ·)) h.not hf).not.congr (by simp)

theorem Index.N.induction {P : I.N → Prop} (n : I.N) (zero : P 0) (succ : ∀ j < n, P j → P (j + 1))
    (h : InternalSet P := by fun_prop) : P n := by
  obtain ⟨Q, s⟩ := h.plot ((internal_const n).clip indexed_id).isPlot
  have e {j} (le : j ≤ n) : P j ↔ ∀ᶠ i in I.𝒰, Q i (j.out i) := by simpa only [N.clip_out_of_le le] using s j.out
  have step : ∀ᶠ i in I.𝒰, ∀ k < n.out i, Q i k → Q i (k + 1) := n.eventually_forall.2 fun j lt =>
    Ultrafilter.eventually_imp.2 fun k =>
      (((e (N.add_one_le_iff.2 lt)).1 (succ j lt ((e lt.le).2 k))).and j.out_succ).mono fun _ k => k.2 ▸ k.1
  refine (e le_rfl).2 ?_
  filter_upwards [step, (e zero_le).1 zero, N.out_zero I] with i step a b
  suffices ∀ k ≤ n.out i, Q i k from this _ le_rfl
  intro k le
  induction k with
  | zero => exact b ▸ a
  | succ k ih => exact step k le (ih (by omega))

end FiniteCoverTheory.DivisibilityMarkings
