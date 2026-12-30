import Gln.GaussianModel.AllRanks.Ample.Cone
namespace Grand.Ample.Inner
open Limit

structure Regime (ι X : Type) [Divisors X] where
  R : ι → ℝ
  ε : ι → ℝ
  ε_pos (i) : 0 < ε i
  ε_le (i) : ε i ≤ 1
  e : ι → X → ℝ
  le_e (i x) : ε i * majorant x ≤ e i x
  e_le : Ord R (fun _ => majorant) e
  Std : ι → ℝ → (X → ℝ) → Prop
  std_add {i M M' D D'} : Std i M D → Std i M' D' → Std i (M + M') fun x => D x + D' x
  std_smul {i c M D} : 0 ≤ c → Std i M D → Std i (c * M) fun x => c * D x
  std_thin {i M D} : 0 ≤ M → (∀ x, |D x| ≤ M * e i x) → Std i M D

namespace Regime
variable {ι X : Type} [Divisors X] (S : Regime ι X)

theorem εh_nonneg (i) (x : X) : 0 ≤ S.ε i * majorant x := mul_nonneg (S.ε_pos i).le (h_nonneg x)

theorem e_nonneg (i x) : 0 ≤ S.e i x := (S.εh_nonneg i x).trans (S.le_e i x)

abbrev Small := Ord S.R fun i (x : X) => S.ε i * majorant x

abbrev Thin := Ord S.R S.e

def UpAt {A : Type} (i : ι) (M : ℝ) (F : A → X → ℝ) : Prop :=
  Compact F ∧ ∃ Q, IsConvex Q ∧ S.Std i M Q ∧ ∀ a, Near (M * S.ε i) fun x => F a x + Q x

def UpAll {A : ι → Type} (F : ∀ i, A i → X → ℝ) : Prop := AuxOrderCondition S.R fun i M => S.UpAt i M (F i)

def Up (u : ι → X → ℝ) : Prop := S.UpAll fun i (_ : Unit) => u i

structure Regular (u : ι → X → ℝ) : Prop where
  up : S.Up u
  down : S.Up fun i x => -u i x

structure Mem (u : ι → X → ℝ) : Prop where
  regular : S.Regular u
  thin : S.Thin u

variable {S} {i : ι} {M M' c : ℝ} {u v w : ι → X → ℝ} {b : ι → ℝ}

theorem std_close {D D' : X → ℝ} (h : S.Std i M D) (l : M ≤ M') (H : ∀ x, |D' x - D x| ≤ (M' - M) * S.e i x) : S.Std i M' D' := by
  simpa using S.std_add h (S.std_thin (sub_nonneg.2 l) H)

theorem std_mono {D : X → ℝ} (h : S.Std i M D) (l : M ≤ M') : S.Std i M' D :=
  std_close h l fun x => by simpa using mul_nonneg (sub_nonneg.2 l) (S.e_nonneg i x)

theorem thin_of_small (h : S.Small u) : S.Thin u :=
  h.trans ((Ord.refl S.e_nonneg).le fun i x => (abs_of_nonneg (S.εh_nonneg i x)).trans_le (S.le_e i x))

namespace UpAt
variable {A A' : Type} {F G : A → X → ℝ}
theorem congr (h : S.UpAt i M F) (l : M ≤ M') (H : ∀ a x, F a x = G a x) : S.UpAt i M' G := by
  obtain rfl := funext₂ H
  obtain ⟨k, Q, h1, h2, h3⟩ := h
  exact ⟨k, Q, h1, std_mono h2 l, fun a => (h3 a).congr (mul_le_mul_of_nonneg_right l (S.ε_pos i).le) fun _ => rfl⟩

theorem of_near (k : Compact F) (l : 0 ≤ M) (h : ∀ a, Near (M * S.ε i) (F a)) : S.UpAt i M F :=
  ⟨k, _, IsConvex.zero, S.std_thin l fun x => by simpa using mul_nonneg l (S.e_nonneg i x), by simpa using h⟩

theorem upAt_of_isConvex (k : Compact F) (l : 0 ≤ M) (h : ∀ a, IsConvex (F a)) : S.UpAt i M F :=
  of_near k l fun a => (Near.of_isConvex (h a)).congr (mul_nonneg l (S.ε_pos i).le) fun _ => rfl

theorem add (h : S.UpAt i M F) (h' : S.UpAt i M' G) : S.UpAt i (M + M') fun a x => F a x + G a x :=
  let ⟨k, _, h1, h2, h3⟩ := h; let ⟨l, _, g1, g2, g3⟩ := h'
  ⟨k.add l, _, h1.add g1, S.std_add h2 g2, fun a => ((h3 a).add (g3 a)).congr (add_mul ..).ge fun x => by ring⟩

theorem comp (h : S.UpAt i M F) (f : A' → A) : S.UpAt i M fun a => F (f a) :=
  let ⟨k, Q, h1, h2, h3⟩ := h; ⟨k.comp f, Q, h1, h2, fun _ => h3 _⟩

theorem smul (h : S.UpAt i M F) (l : 0 ≤ M) (hc : 0 ≤ c) {t : A → ℝ} (t0 : ∀ a, 0 ≤ t a) (t1 : ∀ a, t a ≤ c) :
    S.UpAt i (c * M) fun a x => t a * F a x := by
  obtain ⟨k, Q, h1, h2, h3⟩ := h
  refine ⟨k.smul fun a => (abs_of_nonneg (t0 a)).trans_le (t1 a), _, h1.const_mul hc, S.std_smul hc h2, fun a => ?_⟩
  refine (((h3 a).smul (t0 a)).add (.of_isConvex (h1.const_mul (sub_nonneg.2 (t1 a))))).congr ?_ fun x => by ring
  have := S.ε_pos i
  grw [t1 a]; linarith

theorem sum {J : Type} (s : Finset J) {F : J → A → X → ℝ} {M : J → ℝ} (h : ∀ j, S.UpAt i (M j) (F j)) :
    S.UpAt i (∑ j ∈ s, M j) fun a x => ∑ j ∈ s, F j a x := by
  induction s using Finset.cons_induction with
  | empty => exact upAt_of_isConvex (.const (Divisors.exists_le IsConvex.zero)) le_rfl fun _ => IsConvex.zero
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih
end UpAt

namespace UpAll
variable {A A' J : ι → Type} {F G : ∀ i, A i → X → ℝ}
theorem congr (h : S.UpAll F) (H : ∀ i a x, F i a x = G i a x) : S.UpAll G := funext₃ H ▸ h

theorem upAll_of_isConvex (k : ∀ i, Compact (F i)) (h : ∀ i a, IsConvex (F i a)) : S.UpAll F :=
  .of_forall fun i _ l => .upAt_of_isConvex (k i) (zero_le_one.trans l) (h i)

theorem comp (h : S.UpAll F) (f : ∀ i, A' i → A i) : S.UpAll fun i a => F i (f i a) := h.mono fun _ _ _ h => h.comp _

theorem add (h : S.UpAll F) (h' : S.UpAll G) : S.UpAll fun i a x => F i a x + G i a x :=
  (h.and h').poly (fun M => M + M) fun _ _ _ h _ l => (h.1.add h.2).congr l fun _ _ => rfl

theorem smul (h : S.UpAll F) (hb : Bounded S.R b) {t : ∀ i, A i → ℝ} (t0 : ∀ i a, 0 ≤ t i a) (t1 : ∀ i a, t i a ≤ b i) :
    S.UpAll fun i a x => t i a * F i a x :=
  (h.and (.le hb)).poly (fun M => M * M) fun i _ m h _ l =>
    (h.1.smul (zero_le_one.trans m) (zero_le_one.trans m) (t0 i) fun a => (t1 i a).trans h.2).congr l fun _ _ => rfl

theorem mean [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] {t : ∀ i, J i → ℝ} (t0 : ∀ i j, 0 ≤ t i j) (ht : Bounded S.R fun i => ∑ j, t i j)
    {F : ∀ i, J i → A i → X → ℝ} (h : ∀ s : ∀ i, J i, S.UpAll fun i => F i (s i)) : S.UpAll fun i a x => ∑ j, t i j * F i j a x := by
  refine ((AuxOrderCondition.uniform (P := fun i j M => S.UpAt i M (F i j)) h).and (.le ht)).poly (fun M => M * M) fun i M m h _ l => ?_
  refine (UpAt.sum .univ fun j => (h.1 j).smul (by linarith) (t0 i j) (fun _ => t0 i j) fun _ => le_rfl).congr ?_ fun _ _ => rfl
  grw [← Finset.sum_mul, h.2, l]

theorem sum [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    {F : ∀ i, J i → A i → X → ℝ} (h : ∀ s : ∀ i, J i, S.UpAll fun i => F i (s i)) : S.UpAll fun i a x => ∑ j, F i j a x := by
  simpa using mean (t := fun _ _ => 1) (by simp) (by simpa using hJ) h

theorem isLUB (h : S.UpAll F) (H : ∀ i x, IsLUB (Set.range (F i · x)) (u i x)) : S.Up u := by
  refine h.poly (fun M => M + 1) fun i M _ ⟨k, Q, h1, h2, h3⟩ M' l => ?_
  have N : Near (M' * S.ε i) fun x => u i x + Q x := .isLUB h3 (k.add (.const (Divisors.exists_le h1)))
    (fun x => by have := (OrderIso.addRight (Q x)).isLUB_image'.2 (H i x); rwa [← Set.range_comp] at this)
    (mul_lt_mul_of_pos_right (by linarith) (S.ε_pos i))
  refine ⟨.const ?_, Q, h1, std_mono h2 (by linarith), fun _ => N⟩
  obtain ⟨a, ha⟩ := N.size
  obtain ⟨c, hc⟩ := Divisors.exists_le h1
  exact ⟨a + c, fun x => by have := ha x; have := hc x; rw [add_mul]; grind⟩

theorem pos (h : S.UpAll F) : S.UpAll fun i a x => max (F i a x) 0 := h.mono fun i M m ⟨k, Q, h1, h2, h3⟩ =>
  ⟨k.pos, Q, h1, h2, fun a => ((h3 a).max ((Near.of_isConvex h1).congr (mul_nonneg (by linarith) (S.ε_pos i).le) fun _ => (zero_add _).symm)).congr
    le_rfl fun _ => max_add_add_right ..⟩

theorem attained (h : S.UpAll F) (l : ∀ i a x, F i a x ≤ u i x) (H : ∀ i x, ∃ a, F i a x = u i x) : S.Up u :=
  h.isLUB fun i x => IsGreatest.isLUB ⟨H i x, Set.forall_mem_range.2 fun a => l i a x⟩
end UpAll

namespace Up
theorem all {A : ι → Type} (h : S.Up u) : S.UpAll fun i (_ : A i) => u i := UpAll.comp h fun _ _ => ()

theorem congr (h : S.Up u) (H : ∀ i x, u i x = v i x) : S.Up v := funext₂ H ▸ h

theorem up_of_isConvex (h : ∀ i, IsConvex (u i)) : S.Up u := UpAll.upAll_of_isConvex (fun i => .const (Divisors.exists_le (h i))) fun i _ => h i

theorem of_small (h : S.Small u) : S.Up u := AuxOrderCondition.mono h fun i M m h =>
  have N : Near (M * S.ε i) (u i) := ⟨_, IsConvex.zero, by simpa [mul_assoc] using h⟩
  .of_near (.const N.size) (by linarith) fun _ => N

theorem add (h : S.Up u) (h' : S.Up v) : S.Up fun i x => u i x + v i x := UpAll.add h h'

theorem smul (h : S.Up u) (hb : Bounded S.R b) (h0 : ∀ i, 0 ≤ b i) : S.Up fun i x => b i * u i x :=
  UpAll.smul h hb (fun i _ => h0 i) fun _ _ => le_rfl

theorem sum {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    {u : ∀ i, J i → X → ℝ} (h : ∀ s : ∀ i, J i, S.Up fun i => u i (s i)) : S.Up fun i x => ∑ j, u i j x :=
  UpAll.sum (F := fun i j _ => u i j) hJ h

theorem max (h : S.Up u) (h' : S.Up v) : S.Up fun i x => max (u i x) (v i x) := by
  refine ((h.all.smul (.const 1) (t := fun _ (a : Bool) => if a then 1 else 0) (by simp) (by simp)).add
    (h'.all.smul (.const 1) (t := fun _ (a : Bool) => if a then 0 else 1) (by simp) (by simp))).attained (by simp) fun i x => ?_
  simpa using le_total _ _

theorem of_std (h : S.Up u) (H : AuxOrderCondition S.R fun i M => S.Std i M (u i)) : S.Regular u := by
  refine ⟨h, (h.and H).poly (fun M => 3 * M) fun i M m ⟨⟨k, Q, h1, h2, h3⟩, s⟩ M' l => ?_⟩
  obtain ⟨P, hP, N⟩ := h3 ()
  have := S.ε_pos i
  have := h_nonneg (X := X)
  refine ⟨by simpa using k.smul (c := fun _ => -1) fun _ => le_rfl, P, hP, std_close (S.std_add s h2) (by linarith) fun x => ?_,
    fun _ => ⟨Q, h1, fun x => ?_⟩⟩
  · grw [abs_sub_comm, N x, mul_assoc, S.le_e]; exact mul_le_mul_of_nonneg_right (by linarith) (S.e_nonneg i x)
  · have := this x
    grw [show -u i x + P x - Q x = -(u i x + Q x - P x) by ring, abs_neg, N x, show M ≤ M' by linarith]

theorem mem (h : S.Up u) (H : S.Thin u) : S.Mem u := ⟨h.of_std (AuxOrderCondition.mono H fun _ _ m => S.std_thin (zero_le_one.trans m)), H⟩
end Up

namespace Regular
theorem congr (h : S.Regular u) (H : ∀ i x, u i x = v i x) : S.Regular v := funext₂ H ▸ h

theorem neg (h : S.Regular u) : S.Regular fun i x => -u i x := ⟨h.down, by simpa using h.up⟩

theorem add (h : S.Regular u) (h' : S.Regular v) : S.Regular fun i x => u i x + v i x :=
  ⟨h.up.add h'.up, (h.down.add h'.down).congr fun _ _ => by ring⟩

theorem sub (h : S.Regular u) (h' : S.Regular v) : S.Regular fun i x => u i x - v i x := h.add h'.neg

theorem close (h : S.Regular u) (H : S.Small fun i x => v i x - u i x) : S.Regular v := by
  simpa using h.add ⟨.of_small H, .of_small H.neg⟩

theorem all {A : ι → Type} (h : S.Regular u) (hb : Bounded S.R b) {t : ∀ i, A i → ℝ} (ht : ∀ i a, |t i a| ≤ b i) :
    S.UpAll fun i a x => t i a * u i x :=
  ((h.up.all.smul (hb.add hb) (t := fun i a => t i a + b i) (by grind) (by grind)).add
    (h.down.all.smul hb (t := fun i (_ : A i) => b i) (fun i a => (abs_nonneg _).trans (ht i a)) fun _ _ => le_rfl)).congr fun _ _ _ => by ring

theorem smul (h : S.Regular u) (hb : Bounded S.R b) : S.Regular fun i x => b i * u i x :=
  ⟨h.all hb.abs fun _ _ => le_rfl, Up.congr (u := fun i x => b i * -u i x) (h.neg.all hb.abs fun _ _ => le_rfl) (by simp)⟩

variable {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
theorem mean {t : ∀ i, J i → ℝ} (t0 : ∀ i j, 0 ≤ t i j) (ht : Bounded S.R fun i => ∑ j, t i j)
    {u : ∀ i, J i → X → ℝ} (h : ∀ s : ∀ i, J i, S.Regular fun i => u i (s i)) : S.Regular fun i x => ∑ j, t i j * u i j x :=
  ⟨UpAll.mean (F := fun i j _ => u i j) t0 ht fun s => (h s).up,
    (UpAll.mean (F := fun i j _ x => -u i j x) t0 ht fun s => (h s).down).congr (by simp)⟩

theorem sum (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    {u : ∀ i, J i → X → ℝ} (h : ∀ s : ∀ i, J i, S.Regular fun i => u i (s i)) : S.Regular fun i x => ∑ j, u i j x := by
  simpa using mean (t := fun _ _ => 1) (by simp) (by simpa using hJ) h
end Regular

theorem Up.of_subgradient {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    (u : ∀ i, J i → X → ℝ) (h : ∀ s : ∀ i, J i, S.Regular fun i => u i (s i)) (hb : Bounded S.R b)
    (H : ∀ i x, ∃ c : J i → ℝ, (∀ j, |c j| ≤ b i) ∧ w i x ≤ ∑ j, c j * u i j x ∧ ∀ y, ∑ j, c j * u i j y ≤ w i y + b i * (S.ε i * majorant y)) :
    S.Up w := by
  choose c h1 h2 h3 using H
  have L (i y) := have : Nonempty X := ⟨y⟩; isLUB_ciSup (f := fun x => ∑ j, c i x j * u i j y) ⟨_, Set.forall_mem_range.2 fun x => h3 i x y⟩
  refine (((UpAll.sum (F := fun i j x y => c i x j * u i j y) hJ fun s => (h s).all hb fun i x => h1 i x _).isLUB L).add
    (.of_small (u := fun i y => w i y - ⨆ x, ∑ j, c i x j * u i j y) (.of_le S.εh_nonneg hb fun i y => ?_))).congr fun _ _ => add_sub_cancel _ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((h2 i y).trans ((L i y).1 ⟨y, rfl⟩))), sub_le_iff_le_add']
  exact (L i y).2 (Set.forall_mem_range.2 fun x => h3 i x y)

theorem Up.regular (h : S.Up w) (hu : S.Regular u) (H : S.Thin fun i x => w i x - u i x) : S.Regular w := by
  simpa using ((h.add hu.down).mem H).regular.add hu

namespace Mem
theorem congr (h : S.Mem u) (H : ∀ i x, u i x = v i x) : S.Mem v := funext₂ H ▸ h

theorem of_small (H : S.Small u) : S.Mem u := (Up.of_small H).mem (thin_of_small H)

theorem zero : S.Mem fun _ _ => 0 := of_small (.zero S.εh_nonneg)

theorem neg (h : S.Mem u) : S.Mem fun i x => -u i x := ⟨h.1.neg, h.2.neg⟩

theorem add (h : S.Mem u) (h' : S.Mem v) : S.Mem fun i x => u i x + v i x := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem sub (h : S.Mem u) (h' : S.Mem v) : S.Mem fun i x => u i x - v i x := h.add h'.neg

theorem close (h : S.Mem u) (H : S.Small fun i x => v i x - u i x) : S.Mem v := by simpa using h.add (of_small H)

theorem smul (h : S.Mem u) (hb : Bounded S.R b) : S.Mem fun i x => b i * u i x := ⟨h.1.smul hb, h.2.smul hb⟩

theorem max (h : S.Mem u) (h' : S.Mem v) : S.Mem fun i x => max (u i x) (v i x) := (h.1.up.max h'.1.up).mem (h.2.max h'.2)

theorem min (h : S.Mem u) (h' : S.Mem v) : S.Mem fun i x => min (u i x) (v i x) := (h.neg.max h'.neg).neg.congr (by simp [max_neg_neg])

theorem sum {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ))
    {u : ∀ i, J i → X → ℝ} (h : ∀ s : ∀ i, J i, S.Mem fun i => u i (s i)) : S.Mem fun i x => ∑ j, u i j x :=
  ⟨.sum hJ fun s => (h s).1, .sum hJ fun s => (h s).2⟩
end Mem
end Regime
end Grand.Ample.Inner
