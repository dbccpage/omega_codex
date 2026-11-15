import dag.derivations.«09_information».f2_interval_domain.IntervalDomain

/-! F2 accumulation from finite local linear models and controlled remainders.
Completion and fine schedules, when used, are explicit supplied data. -/
namespace F2FundamentalCalculus
open Lean.Grind Std WitnessedDifference.LocalCalculus
open WitnessedDifference.ConstructiveOrderedField F2IntervalDomain
open Preorder OrderedAdd
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
set_option autoImplicit false
attribute [local instance] Semiring.natCast Ring.intCast

local notation "Point" => UnitPoint R

theorem telescope (x y z : R) : (y-x)+(z-y)=z-x := by
  rw [Semiring.add_comm,sub_add_sub_cancel]
theorem shared_right_sub (x y c : R) : (x+c)-(y+c)=x-y := by
  calc
    (x+c)-(y+c) = (x-y)+(c-c) := by
      simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add]; ac_rfl
    _ = x-y := by rw [AddCommGroup.sub_self,AddCommMonoid.add_zero]
theorem shared_left_sub (x y c : R) : (c+x)-(c+y)=x-y := by
  rw [Semiring.add_comm c x,Semiring.add_comm c y,shared_right_sub]
theorem sub_mono {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a-d ≤ b-c := by
  have hn : -d ≤ -c := neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hcd)
  simpa only [Ring.sub_eq_add_neg] using add_le_add hab hn
theorem weighted_telescope (k x y z : R) : k*(y-x)+k*(z-y)=k*(z-x) := by
  rw [← Semiring.left_distrib,telescope]
theorem exchange_subs (a b c d : R) : (a-b)-(c-d)=(a-c)-(b-d) := by
  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add,AddCommGroup.neg_neg]
  simp only [Semiring.add_assoc,Semiring.add_comm,AddCommMonoid.add_left_comm]
def increment (F : Point → R) (x y : Point) := F y-F x
def linear (g : Point → R) (x y : Point) := g x*(y.val-x.val)
def remainder (F g : Point → R) (x y : Point) := increment F x y-linear g x y
def defect (A : Point → Point → R) (x y z : Point) := A x y+A y z-A x z

theorem increment_flat (F : Point → R) (x y z : Point) : defect (increment F) x y z=0 := by
  simp only [defect,increment,telescope,AddCommGroup.sub_self]
theorem linear_defect (g : Point → R) (x y z : Point) :
    defect (linear g) x y z=(g y-g x)*(z.val-y.val) := by
  simp only [defect,linear]
  rw [← telescope x.val y.val z.val,Semiring.left_distrib,shared_left_sub,← sub_mul]
theorem remainder_cancels_defect (F g : Point → R) (x y z : Point) :
    defect (remainder F g) x y z= -defect (linear g) x y z := by
  have he : defect (remainder F g) x y z=
      defect (increment F) x y z-defect (linear g) x y z := by
    simp only [defect,remainder]
    rw [add_sub_add,exchange_subs]
  rw [he,increment_flat,Ring.sub_eq_add_neg,AddCommMonoid.zero_add]

/-- Increasing finite paths, including the empty partition of a point. -/
inductive Partition : Point → Point → Type u where
  | nil (a) : Partition a a
  | cons {a b c} (step : a.val < b.val) (tail : Partition b c) : Partition a c

def Partition.size {a b : Point} : Partition a b → Nat
  | .nil _ => 0
  | .cons _ p => p.size+1
def Partition.sum {a b : Point} (p : Partition a b) (A : Point → Point → R) : R :=
  match p with
  | .nil _ => 0
  | Partition.cons (a := x) (b := y) _ tail => A x y+tail.sum A
def Partition.append {a b c : Point} (p : Partition a b) (q : Partition b c) : Partition a c :=
  match p with
  | .nil _ => q
  | .cons h t => .cons h (t.append q)
def Partition.Fine {a b : Point} (p : Partition a b) (d : R) : Prop :=
  match p with
  | .nil _ => True
  | Partition.cons (a := x) (b := y) _ tail => y.val-x.val ≤ d ∧ tail.Fine d

def Partition.mesh {a b : Point} (p : Partition a b) : R :=
  match p with
  | .nil _ => 0
  | Partition.cons (a := x) (b := y) _ tail =>
    if y.val-x.val ≤ tail.mesh then tail.mesh else y.val-x.val

theorem fine_mono {a b : Point} (p : Partition a b) {d e : R}
    (hp : p.Fine d) (hde : d ≤ e) : p.Fine e := by
  induction p with
  | nil => trivial
  | cons _ t ih => exact ⟨le_trans hp.1 hde,ih hp.2⟩
theorem fine_mesh {a b : Point} (p : Partition a b) : p.Fine p.mesh := by
  induction p with
  | nil => trivial
  | cons h t ih =>
    unfold Partition.mesh
    split
    · next hc => exact ⟨hc,ih⟩
    · next hc => exact ⟨le_refl _,fine_mono t ih (le_of_not_le hc)⟩

theorem partition_le {a b : Point} (p : Partition a b) : a.val ≤ b.val := by
  induction p with
  | nil => exact le_refl _
  | cons h _ ih => exact le_trans (Preorder.le_of_lt h) ih
theorem sum_append {a b c : Point} (p : Partition a b) (q : Partition b c) (A) :
    (p.append q).sum A=p.sum A+q.sum A := by
  induction p with
  | nil => simp only [Partition.append,Partition.sum,AddCommMonoid.zero_add]
  | cons h t ih => simp only [Partition.append,Partition.sum,ih,Semiring.add_assoc]
theorem fine_append {a b c : Point} (p : Partition a b) (q : Partition b c) {d : R}
    (hp : p.Fine d) (hq : q.Fine d) : (p.append q).Fine d := by
  induction p with
  | nil => exact hq
  | cons h t ih => exact ⟨hp.1,ih q hp.2 hq⟩
theorem sum_increment (F : Point → R) {a b : Point} (p : Partition a b) :
    p.sum (increment F)=F b-F a := by
  induction p with
  | nil => simp only [Partition.sum,AddCommGroup.sub_self]
  | cons h t ih => simp only [Partition.sum,increment,ih,telescope]
theorem sum_sub {a b : Point} (p : Partition a b) (A B : Point → Point → R) :
    p.sum (fun x y => A x y-B x y)=p.sum A-p.sum B := by
  induction p with
  | nil => simp only [Partition.sum,AddCommGroup.sub_self]
  | cons h t ih => simp only [Partition.sum,ih,add_sub_add]
theorem sum_width {a b : Point} (p : Partition a b) (k : R) :
    p.sum (fun x y => k*(y.val-x.val))=k*(b.val-a.val) := by
  induction p with
  | nil => simp only [Partition.sum,AddCommGroup.sub_self,Semiring.mul_zero]
  | cons h t ih => simp only [Partition.sum,ih,weighted_telescope]
theorem finite_ftc (F g : Point → R) {a b : Point} (p : Partition a b) :
    F b-F a=p.sum (linear g)+p.sum (remainder F g) := by
  have h := sum_sub p (increment F) (linear g)
  rw [sum_increment] at h
  change F b-F a=p.sum (linear g)+p.sum (fun x y => increment F x y-linear g x y)
  rw [h,Semiring.add_comm,AddCommGroup.sub_add_cancel]

/-- Cell-wise refinement, with all intermediate endpoints retained. -/
inductive Refines : {a b : Point} → Partition a b → Partition a b → Prop where
  | nil (a) : Refines (.nil a) (.nil a)
  | cons {a b c} (h : a.val < b.val) (cell : Partition a b)
      {q p : Partition b c} (tail : Refines q p) :
      Refines (cell.append q) (.cons h p)

theorem refinement_prepend {a b c d : Point} {q : Partition b d} {p : Partition c d}
    (hab : a.val < b.val) (hbc : b.val < c.val)
    (hr : Refines q (.cons hbc p)) :
    Refines (.cons hab q) (.cons (Preorder.lt_trans hab hbc) p) := by
  cases hr with
  | cons _ cell ht => exact Refines.cons _ (.cons hab cell) ht

theorem common_refinement {a b : Point} (p q : Partition a b) :
    ∃ r, Refines r p ∧ Refines r q := by
  cases hp : p with
  | nil =>
    cases hq : q with
    | nil => exact ⟨.nil _,.nil _,.nil _⟩
    | cons h t => have ht := partition_le t; exact False.elim (not_lt_of_le ht h)
  | @cons _ x _ hx pt =>
    cases hq : q with
    | nil => have ht := partition_le pt; exact False.elim (not_lt_of_le ht hx)
    | @cons _ y _ hy qt =>
      by_cases he : x.val=y.val
      · have he' : x=y := Subtype.ext he
        subst y
        obtain ⟨r,hp,hq⟩ := common_refinement pt qt
        exact ⟨.cons hx r, .cons hx (.cons hx (.nil _)) hp,
          .cons hy (.cons hx (.nil _)) hq⟩
      · by_cases hxy : x.val ≤ y.val
        · have hxy' := WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hxy he
          obtain ⟨r,hp,hq⟩ := common_refinement pt (.cons hxy' qt)
          exact ⟨.cons hx r,.cons hx (.cons hx (.nil _)) hp,
            refinement_prepend hx hxy' hq⟩
        · have hyx := lt_of_not_le hxy
          obtain ⟨r,hp,hq⟩ := common_refinement (.cons hyx pt) qt
          exact ⟨.cons hy r,refinement_prepend hy hyx hp,
            .cons hy (.cons hy (.nil _)) hq⟩
termination_by p.size+q.size
decreasing_by all_goals (subst_vars; simp_all [Partition.size]; try omega)

/-- Explicit quantitative regularity, rather than an unexplained continuity predicate. -/
structure Modulus (R : Type u) [Field R] [LE R] [LT R] where
  value : R → R
  nonneg : ∀ t, 0 ≤ t → 0 ≤ value t
  mono : ∀ s t, 0 ≤ s → s ≤ t → value s ≤ value t
  small : ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ t, 0 ≤ t → t < d → value t < e

def Variation (g : Point → R) (w : Modulus R) : Prop :=
  ∀ x y, mag (g y-g x) ≤ w.value (mag (y.val-x.val))
def LinearControl (F g : Point → R) (w : Modulus R) : Prop :=
  ∀ x y, mag (remainder F g x y) ≤ mag (y.val-x.val)*w.value (mag (y.val-x.val))

theorem sum_bound {a b : Point} (p : Partition a b) (A : Point → Point → R) (k d : R)
    (hf : p.Fine d)
    (hA : ∀ x y, a.val ≤ x.val → y.val ≤ b.val → x.val < y.val → y.val-x.val ≤ d →
      mag (A x y) ≤ k*(y.val-x.val)) :
    mag (p.sum A) ≤ k*(b.val-a.val) := by
  induction p with
  | nil => simp only [Partition.sum,mag_zero,AddCommGroup.sub_self,Semiring.mul_zero]; exact le_refl _
  | @cons x y z h t ih =>
    have ht := partition_le t
    have hi := ih hf.2 (fun u v hu hv huv hd => hA u v (le_trans (Preorder.le_of_lt h) hu) hv huv hd)
    have hs := add_le_add (hA x y (le_refl _) ht h hf.1) hi
    have hm := le_trans (mag_add (A x y) (t.sum A)) hs
    simp only [Partition.sum]
    have he := weighted_telescope k x.val y.val z.val
    rw [he] at hm
    exact hm

theorem fine_two {a b : Point} (p : Partition a b) : p.Fine (1+1) := by
  induction p with
  | nil => trivial
  | @cons x y z h t ih =>
    refine ⟨?_,ih⟩
    have hx := x.property.1
    have hy := y.property.2
    have hb : y.val-x.val ≤ 1 := by
      simpa only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero] using sub_mono hy hx
    have ho : (1:R) < 1+1 := by
      simpa only [AddCommMonoid.add_zero] using add_lt_right (1:R) OrderedRing.zero_lt_one
    exact le_trans hb (Preorder.le_of_lt ho)

theorem linear_sum_bound {a b : Point} (p : Partition a b) (g : Point → R) (c k : R)
    (hg : ∀ x : Point, a.val ≤ x.val → x.val ≤ b.val → mag (g x-c) ≤ k) :
    mag (p.sum (linear g)-c*(b.val-a.val)) ≤ k*(b.val-a.val) := by
  have hs := sum_bound p (fun x y => linear g x y-c*(y.val-x.val)) k (1+1) (fine_two p)
    (fun x y hx hy hxy _ => by
      have he : linear g x y-c*(y.val-x.val)=(g x-c)*(y.val-x.val) := (sub_mul _ _ _).symm
      rw [he,mag_mul,mag_of_nonneg (sub_nonneg_iff.mpr (Preorder.le_of_lt hxy))]
      exact mul_le_right (hg x hx (le_trans (Preorder.le_of_lt hxy) hy))
        (sub_nonneg_iff.mpr (Preorder.le_of_lt hxy)))
  rw [sum_sub,sum_width] at hs
  exact hs

theorem refinement_error {a b : Point} {q p : Partition a b} (hr : Refines q p)
    (g : Point → R) (w : Modulus R) (hg : Variation g w) {d : R} (hf : p.Fine d) :
    mag (q.sum (linear g)-p.sum (linear g)) ≤ w.value d*(b.val-a.val) := by
  induction hr with
  | nil => simp only [Partition.sum,AddCommGroup.sub_self,mag_zero,Semiring.mul_zero]; exact le_refl _
  | @cons x y z h cell q p ht ih =>
    have hc := linear_sum_bound cell g (g x) (w.value d) (fun t hxt hty => by
      have h0 := sub_nonneg_iff.mpr hxt
      have hd : t.val-x.val ≤ d := le_trans (sub_mono hty (le_refl _)) hf.1
      have hv := hg x t
      rw [mag_of_nonneg h0] at hv
      exact le_trans hv (w.mono _ _ h0 hd))
    have hi := ih hf.2
    have hm := le_trans (mag_add (cell.sum (linear g)-linear g x y)
      (q.sum (linear g)-p.sum (linear g))) (add_le_add hc hi)
    rw [sum_append]
    simp only [Partition.sum]
    have he : cell.sum (linear g)+q.sum (linear g)-(linear g x y+p.sum (linear g)) =
        (cell.sum (linear g)-linear g x y)+(q.sum (linear g)-p.sum (linear g)) := (add_sub_add _ _ _ _).symm
    rw [he]
    have hw := weighted_telescope (w.value d) x.val y.val z.val
    rw [hw] at hm
    exact hm

theorem mag_triangle (x y z : R) : mag (x-z) ≤ mag (x-y)+mag (y-z) := by
  have h := mag_add (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  exact h

theorem partition_comparison {a b : Point} (p q : Partition a b) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) {d e : R} (hp : p.Fine d) (hq : q.Fine e) :
    mag (p.sum (linear g)-q.sum (linear g)) ≤
      (w.value d+w.value e)*(b.val-a.val) := by
  obtain ⟨r,hrp,hrq⟩ := common_refinement p q
  have h1 := refinement_error hrp g w hg hp
  have h2 := refinement_error hrq g w hg hq
  rw [mag_sub_swap] at h1
  have hm := le_trans (mag_triangle (p.sum (linear g)) (r.sum (linear g)) (q.sum (linear g)))
    (add_le_add h1 h2)
  simpa only [Semiring.right_distrib] using hm

theorem finite_error_bound (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w)
    {a b : Point} (p : Partition a b) {d : R} (hf : p.Fine d) :
    mag (F b-F a-p.sum (linear g)) ≤ w.value d*(b.val-a.val) := by
  have hs := sum_bound p (remainder F g) (w.value d) d hf (fun x y _ _ hxy hd => by
    have h0 := sub_nonneg_iff.mpr (Preorder.le_of_lt hxy)
    have ht := hF x y
    rw [mag_of_nonneg h0] at ht
    have hw := mul_le_left (w.mono _ _ h0 hd) h0
    rw [CommRing.mul_comm (y.val-x.val) (w.value d)] at hw
    exact le_trans ht hw)
  have he := finite_ftc F g p
  have he' : F b-F a-p.sum (linear g)=p.sum (remainder F g) := by
    rw [he,Semiring.add_comm,AddCommGroup.add_sub_cancel]
  rw [he']
  exact hs

theorem curvature_bound (g : Point → R) (w : Modulus R) (hg : Variation g w)
    (x y z : Point) (hxy : x.val ≤ y.val) (hyz : y.val ≤ z.val) :
    mag (defect (linear g) x y z) ≤ w.value (y.val-x.val)*(z.val-y.val) := by
  rw [linear_defect,mag_mul,mag_of_nonneg (sub_nonneg_iff.mpr hyz)]
  have hv := hg x y
  rw [mag_of_nonneg (sub_nonneg_iff.mpr hxy)] at hv
  exact mul_le_right hv (sub_nonneg_iff.mpr hyz)

theorem finite_mesh_error (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w)
    {a b : Point} (p : Partition a b) :
    mag (F b-F a-p.sum (linear g)) ≤ w.value p.mesh*(b.val-a.val) :=
  finite_error_bound F g w hF p (fine_mesh p)

theorem width_le_one (a b : Point) : b.val-a.val ≤ 1 := by
  have ha := a.property.1
  have hb := b.property.2
  simpa only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero] using sub_mono hb ha

theorem modulus_small_positive (w : Modulus R) {e : R} (he : 0 < e) :
    ∃ d, 0 < d ∧ w.value d < e := by
  obtain ⟨d,hd,hw⟩ := w.small e he
  exact ⟨half d,half_pos hd,hw _ (Preorder.le_of_lt (half_pos hd)) (half_lt hd)⟩

theorem comparison_small {a b : Point} (p q : Partition a b) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) {d e : R} (hd : 0 < d)
    (hw : w.value d < half e) (hp : p.Fine d) (hq : q.Fine d) :
    mag (p.sum (linear g)-q.sum (linear g)) < e := by
  have hn := w.nonneg d (Preorder.le_of_lt hd)
  have hn2 : 0 ≤ w.value d+w.value d := by simpa only [AddCommMonoid.zero_add] using add_le_add hn hn
  have h1 := partition_comparison p q g w hg hp hq
  have h2 := mul_le_left (width_le_one a b) hn2
  rw [Semiring.mul_one] at h2
  have h3 := add_lt_add hw hw
  rw [half_add] at h3
  exact Preorder.lt_of_le_of_lt (le_trans h1 h2) h3

def SeqLimit (s : Nat → R) (l : R) : Prop :=
  ∀ e, 0 < e → ∃ N, ∀ n, N ≤ n → mag (s n-l) < e
def Cauchy (s : Nat → R) : Prop :=
  ∀ e, 0 < e → ∃ N, ∀ m n, N ≤ m → N ≤ n → mag (s m-s n) < e

/-- A supplied operation with a proof of convergence, not a new axiom or real construction. -/
structure Completion (R : Type u) [Field R] [LE R] [DecidableLE R] [LT R] where
  complete : (s : Nat → R) → Cauchy s → {l : R // SeqLimit s l}

/-- Cofinal finite meshes are supplied separately; no Archimedean law is silently used. -/
structure Schedule (a b : Point) where
  partition : Nat → Partition a b
  fine : ∀ d, 0 < d → ∃ N, ∀ n, N ≤ n → (partition n).Fine d

theorem seq_unique {s : Nat → R} {l m : R} (hl : SeqLimit s l) (hm : SeqLimit s m) : l=m := by
  by_cases he : l=m
  · exact he
  · have hp := mag_pos (fun hz => he (AddCommGroup.sub_eq_zero_iff.mp hz))
    obtain ⟨N,hN⟩ := hl (half (mag (l-m))) (half_pos hp)
    obtain ⟨M,hM⟩ := hm (half (mag (l-m))) (half_pos hp)
    have h1 := hN (max N M) (Nat.le_max_left _ _)
    have h2 := hM (max N M) (Nat.le_max_right _ _)
    rw [mag_sub_swap] at h1
    have h3 := add_lt_add h1 h2
    rw [half_add] at h3
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt (mag_triangle l _ m) h3))

theorem seq_add {s t : Nat → R} {l m : R} (hl : SeqLimit s l) (hm : SeqLimit t m) :
    SeqLimit (fun n => s n+t n) (l+m) := by
  intro e he
  obtain ⟨N,hN⟩ := hl (half e) (half_pos he)
  obtain ⟨M,hM⟩ := hm (half e) (half_pos he)
  refine ⟨max N M,fun n hn => ?_⟩
  have h1 := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := add_lt_add h1 h2
  rw [half_add] at h3
  rw [← add_sub_add]
  exact Preorder.lt_of_le_of_lt (mag_add _ _) h3

theorem seq_closed_bound {s : Nat → R} {l c B : R} (hl : SeqLimit s l)
    (hb : ∀ n, mag (s n-c) ≤ B) : mag (l-c) ≤ B := by
  by_cases h : mag (l-c) ≤ B
  · exact h
  · have he : 0 < mag (l-c)-B := sub_pos_iff.mpr (lt_of_not_le h)
    obtain ⟨N,hN⟩ := hl _ he
    have hc := hN N (Nat.le_refl _)
    rw [mag_sub_swap] at hc
    have ht := mag_triangle l (s N) c
    have hbn := hb N
    have hs := le_trans ht (add_le_add (le_refl _) hbn)
    have hh := add_lt_left hc B
    rw [AddCommGroup.sub_add_cancel] at hh
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt hs hh))

def SumLimit (g : Point → R) (a b : Point) (l : R) : Prop :=
  ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ p : Partition a b,
    p.Fine d → mag (p.sum (linear g)-l) < e

theorem sums_cauchy {a b : Point} (S : Schedule a b) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) : Cauchy (fun n => (S.partition n).sum (linear g)) := by
  intro e he
  obtain ⟨d,hd,hw⟩ := modulus_small_positive w (half_pos he)
  obtain ⟨N,hN⟩ := S.fine d hd
  exact ⟨N,fun m n hm hn => comparison_small (S.partition m) (S.partition n) g w hg hd hw (hN m hm) (hN n hn)⟩

theorem sum_limit_sequence {a b : Point} {g : Point → R} {l : R}
    (hl : SumLimit g a b l) (S : Schedule a b) : SeqLimit (fun n => (S.partition n).sum (linear g)) l := by
  intro e he
  obtain ⟨d,hd,hp⟩ := hl e he
  obtain ⟨N,hN⟩ := S.fine d hd
  exact ⟨N,fun n hn => hp _ (hN n hn)⟩

theorem sequence_sum_limit {a b : Point} (S : Schedule a b) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) {l : R}
    (hl : SeqLimit (fun n => (S.partition n).sum (linear g)) l) : SumLimit g a b l := by
  intro e he
  obtain ⟨d,hd,hw⟩ := modulus_small_positive w (half_pos (half_pos he))
  obtain ⟨N,hN⟩ := S.fine d hd
  obtain ⟨M,hM⟩ := hl (half e) (half_pos he)
  let n := max N M
  refine ⟨d,hd,fun p hp => ?_⟩
  have hc := comparison_small p (S.partition n) g w hg hd hw hp (hN n (Nat.le_max_left _ _))
  have hl' := hM n (Nat.le_max_right _ _)
  have ht := add_lt_add hc hl'
  rw [half_add] at ht
  exact Preorder.lt_of_le_of_lt (mag_triangle (p.sum (linear g)) ((S.partition n).sum (linear g)) l) ht

def accumulation (K : Completion R) {a b : Point} (S : Schedule a b) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) : R :=
  (K.complete (fun n => (S.partition n).sum (linear g)) (sums_cauchy S g w hg)).val

theorem accumulation_sequence (K : Completion R) {a b : Point} (S : Schedule a b)
    (g : Point → R) (w : Modulus R) (hg : Variation g w) :
    SeqLimit (fun n => (S.partition n).sum (linear g)) (accumulation K S g w hg) :=
  (K.complete _ (sums_cauchy S g w hg)).property

theorem accumulation_limit (K : Completion R) {a b : Point} (S : Schedule a b)
    (g : Point → R) (w : Modulus R) (hg : Variation g w) :
    SumLimit g a b (accumulation K S g w hg) :=
  sequence_sum_limit S g w hg (accumulation_sequence K S g w hg)

theorem accumulation_independent (K L : Completion R) {a b : Point} (S T : Schedule a b)
    (g : Point → R) (w v : Modulus R) (hg : Variation g w) (hg' : Variation g v) :
    accumulation K S g w hg=accumulation L T g v hg' :=
  seq_unique (accumulation_sequence K S g w hg)
    (sum_limit_sequence (accumulation_limit L T g v hg') S)

theorem primitive_sum_limit (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w)
    (a b : Point) : SumLimit g a b (F b-F a) := by
  intro e he
  obtain ⟨d,hd,hw⟩ := modulus_small_positive w he
  refine ⟨d,hd,fun p hp => ?_⟩
  have h1 := finite_error_bound F g w hF p hp
  rw [mag_sub_swap] at h1
  have h2 := mul_le_left (width_le_one a b) (w.nonneg d (Preorder.le_of_lt hd))
  rw [Semiring.mul_one] at h2
  exact Preorder.lt_of_le_of_lt (le_trans h1 h2) hw

theorem integrate_derivative (K : Completion R) {a b : Point} (S : Schedule a b)
    (F g : Point → R) (w v : Modulus R) (hg : Variation g w) (hF : LinearControl F g v) :
    accumulation K S g w hg=F b-F a :=
  seq_unique (accumulation_sequence K S g w hg) (sum_limit_sequence (primitive_sum_limit F g v hF a b) S)

def Schedule.append {a b c : Point} (S : Schedule a b) (T : Schedule b c) : Schedule a c where
  partition n := (S.partition n).append (T.partition n)
  fine d hd := by
    obtain ⟨N,hN⟩ := S.fine d hd
    obtain ⟨M,hM⟩ := T.fine d hd
    exact ⟨max N M,fun n hn => fine_append _ _ (hN n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hM n (Nat.le_trans (Nat.le_max_right _ _) hn))⟩

theorem accumulation_additive (K : Completion R) {a b c : Point}
    (S : Schedule a b) (T : Schedule b c) (U : Schedule a c)
    (g : Point → R) (w : Modulus R) (hg : Variation g w) :
    accumulation K U g w hg=accumulation K S g w hg+accumulation K T g w hg := by
  have hs := sum_limit_sequence (accumulation_limit K U g w hg) (S.append T)
  have ht := seq_add (accumulation_sequence K S g w hg) (accumulation_sequence K T g w hg)
  have he : (fun n => ((S.append T).partition n).sum (linear g)) =
      (fun n => (S.partition n).sum (linear g)+(T.partition n).sum (linear g)) := by
    funext n; exact sum_append _ _ _
  rw [he] at hs
  exact seq_unique hs ht

theorem accumulation_reference_bound (K : Completion R) {a b : Point} (S : Schedule a b)
    (g : Point → R) (w : Modulus R) (hg : Variation g w) (c k : R)
    (hb : ∀ x : Point, a.val ≤ x.val → x.val ≤ b.val → mag (g x-c) ≤ k) :
    mag (accumulation K S g w hg-c*(b.val-a.val)) ≤ k*(b.val-a.val) :=
  seq_closed_bound (accumulation_sequence K S g w hg) (fun n => linear_sum_bound (S.partition n) g c k hb)

theorem quotient_error_bound {A h v B : R} (hn : h ≠ 0)
    (hb : mag (A-v*h) ≤ mag h*B) : mag (A/h-v) ≤ B := by
  have he : (A/h-v)*h=A-v*h := by rw [sub_mul,Field.div_mul_cancel hn]
  have hm := congrArg mag he
  rw [mag_mul] at hm
  by_cases ht : mag (A/h-v) ≤ B
  · exact ht
  · have hp := OrderedRing.mul_lt_mul_of_pos_right (lt_of_not_le ht) (mag_pos hn)
    rw [hm,CommRing.mul_comm B (mag h)] at hp
    exact False.elim (not_lt_of_le hb hp)

theorem controlled_derivative (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w)
    (a : Point) : HasUnitDerivAt F a (g a) := by
  intro e he
  obtain ⟨d,hd,hw⟩ := w.small e he
  refine ⟨d,hd,fun x hn hx => ?_⟩
  have hn' : x.val-a.val ≠ 0 := fun h => hn (AddCommGroup.sub_eq_zero_iff.mp h)
  have hb := quotient_error_bound hn' (hF a x)
  exact Preorder.lt_of_le_of_lt hb (hw _ (mag_nonneg _) hx)

/-- A family of cofinal schedules, supplied independently of the completion. -/
structure MeshFamily (R : Type u) [Field R] [LE R] [LT R] where
  schedule : ∀ a b : UnitPoint R, a.val ≤ b.val → Schedule a b

def zeroPoint : Point := ⟨0,le_refl _,Preorder.le_of_lt OrderedRing.zero_lt_one⟩
def primitive (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) (x : Point) : R :=
  accumulation K (M.schedule zeroPoint x x.property.1) g w hg

theorem primitive_forward (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) (x y : Point) (hxy : x.val ≤ y.val) :
    primitive K M g w hg y-primitive K M g w hg x=
      accumulation K (M.schedule x y hxy) g w hg := by
  have h := accumulation_additive K (M.schedule zeroPoint x x.property.1)
    (M.schedule x y hxy) (M.schedule zeroPoint y y.property.1) g w hg
  unfold primitive
  rw [h,Semiring.add_comm,AddCommGroup.add_sub_cancel]

def oriented (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) (x y : Point) : R :=
  if h : x.val ≤ y.val then accumulation K (M.schedule x y h) g w hg
  else -accumulation K (M.schedule y x (le_of_not_le h)) g w hg

theorem primitive_difference (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) (x y : Point) :
    primitive K M g w hg y-primitive K M g w hg x=oriented K M g w hg x y := by
  unfold oriented
  split
  · next h => exact primitive_forward K M g w hg x y h
  · next h =>
    have hf := primitive_forward K M g w hg y x (le_of_not_le h)
    rw [← hf,AddCommGroup.neg_sub]

theorem variation_interval (g : Point → R) (w : Modulus R) (hg : Variation g w)
    {a b c : Point} (hac : a.val ≤ c.val) (hcb : c.val ≤ b.val)
    (x : Point) (hax : a.val ≤ x.val) (hxb : x.val ≤ b.val) :
    mag (g x-g c) ≤ w.value (b.val-a.val) := by
  have hb : mag (x.val-c.val) ≤ b.val-a.val := mag_le (sub_mono hxb hac)
    (by rw [AddCommGroup.neg_sub]; exact sub_mono hcb hax)
  exact le_trans (hg c x) (w.mono _ _ (mag_nonneg _) hb)

theorem primitive_control (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) : LinearControl (primitive K M g w hg) g w := by
  intro a x
  by_cases hax : a.val ≤ x.val
  · have hb := accumulation_reference_bound K (M.schedule a x hax) g w hg (g a)
      (w.value (x.val-a.val)) (variation_interval g w hg (le_refl _) hax)
    unfold remainder increment linear
    rw [primitive_forward K M g w hg a x hax,mag_of_nonneg (sub_nonneg_iff.mpr hax)]
    simpa only [CommRing.mul_comm] using hb
  · have hxa := le_of_not_le hax
    have hb := accumulation_reference_bound K (M.schedule x a hxa) g w hg (g a)
      (w.value (a.val-x.val)) (variation_interval g w hg hxa (le_refl _))
    have hf := primitive_forward K M g w hg x a hxa
    have he : remainder (primitive K M g w hg) g a x =
        -(accumulation K (M.schedule x a hxa) g w hg-g a*(a.val-x.val)) := by
      unfold remainder increment linear
      rw [← hf,← AddCommGroup.neg_sub (x.val) (a.val),Ring.mul_neg]
      simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add,AddCommGroup.neg_neg]
      simp only [Semiring.add_assoc,Semiring.add_comm]
    rw [he,mag_neg,mag_sub_swap x.val a.val,mag_of_nonneg (sub_nonneg_iff.mpr hxa)]
    simpa only [CommRing.mul_comm] using hb

theorem differentiate_accumulation (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) (a : Point) :
    HasUnitDerivAt (primitive K M g w hg) a (g a) :=
  controlled_derivative _ g w (primitive_control K M g w hg) a

theorem interior_extension_derivative (K : Completion R) (M : MeshFamily R) (g : Point → R)
    (w : Modulus R) (hg : Variation g w) (a : Point) (ha : 0 < a.val) (ha1 : a.val < 1) :
    HasDerivAt (extend (primitive K M g w hg)) a.val (g a) :=
  derivative_of_extension (extend_agrees _) ha ha1 (differentiate_accumulation K M g w hg a)

def doubled (w : Modulus R) : Modulus R where
  value t := w.value t+w.value t
  nonneg t ht := by simpa only [AddCommMonoid.zero_add] using add_le_add (w.nonneg t ht) (w.nonneg t ht)
  mono s t hs hst := add_le_add (w.mono s t hs hst) (w.mono s t hs hst)
  small e he := by
    obtain ⟨d,hd,hw⟩ := w.small (half e) (half_pos he)
    refine ⟨d,hd,fun t ht htd => ?_⟩
    have h := add_lt_add (hw t ht htd) (hw t ht htd)
    simpa only [half_add] using h

theorem controlled_variation (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w) :
    Variation g (doubled w) := by
  intro x y
  by_cases he : y.val=x.val
  · have he' : y=x := Subtype.ext he
    subst y
    simp only [AddCommGroup.sub_self,mag_zero]
    exact (doubled w).nonneg 0 (le_refl _)
  · have hn : y.val-x.val ≠ 0 := fun h => he (AddCommGroup.sub_eq_zero_iff.mp h)
    have h1 := hF x y
    have h2 := hF y x
    rw [mag_sub_swap x.val y.val] at h2
    have ht := le_trans (mag_add (remainder F g x y) (remainder F g y x)) (add_le_add h1 h2)
    have hsum : remainder F g x y+remainder F g y x=(g y-g x)*(y.val-x.val) := by
      unfold remainder
      rw [add_sub_add]
      have hi : increment F x y+increment F y x=0 := by
        unfold increment; rw [sub_add_sub_cancel,AddCommGroup.sub_self]
      rw [hi]
      unfold linear
      rw [← AddCommGroup.neg_sub y.val x.val,Ring.mul_neg,← Ring.sub_eq_add_neg,← sub_mul]
      rw [Ring.sub_eq_add_neg,AddCommMonoid.zero_add,← Ring.neg_mul,AddCommGroup.neg_sub]
    rw [hsum,mag_mul] at ht
    have hb : mag (g y-g x)*mag (y.val-x.val) ≤
        (w.value (mag (y.val-x.val))+w.value (mag (y.val-x.val)))*mag (y.val-x.val) := by
      simpa only [← Semiring.left_distrib,CommRing.mul_comm] using ht
    by_cases hh : mag (g y-g x) ≤ (doubled w).value (mag (y.val-x.val))
    · exact hh
    · have hc := OrderedRing.mul_lt_mul_of_pos_right (lt_of_not_le hh) (mag_pos hn)
      exact False.elim (not_lt_of_le hb hc)

theorem ftc_local_linear (K : Completion R) {a b : Point} (S : Schedule a b)
    (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w) :
    (∀ x, HasUnitDerivAt F x (g x)) ∧
    accumulation K S g (doubled w) (controlled_variation F g w hF)=F b-F a :=
  ⟨controlled_derivative F g w hF,
    integrate_derivative K S F g (doubled w) w (controlled_variation F g w hF) hF⟩

def zeroModulus : Modulus R where
  value _ := 0
  nonneg _ _ := le_refl _
  mono _ _ _ _ := le_refl _
  small _e he := ⟨1,OrderedRing.zero_lt_one,fun _ _ _ => he⟩
def identityModulus : Modulus R where
  value t := t
  nonneg _ ht := ht
  mono _ _ _ ht := ht
  small e he := ⟨e,he,fun _ _ ht => ht⟩

def squareCurve (x : Point) : R := x.val*x.val
def squareSlope (x : Point) : R := x.val+x.val
def peakCurve (x : Point) : R := x.val*(1-x.val)
def peakSlope (x : Point) : R := 1-x.val-x.val
def bowlCurve (c : R) (x : Point) : R := (x.val-c)*(x.val-c)
def bowlSlope (c : R) (x : Point) : R := (x.val-c)+(x.val-c)

theorem affine_remainder (c b : R) (x y : Point) :
    remainder (fun t => c*t.val+b) (fun _ => c) x y=0 := by
  unfold remainder increment linear
  rw [shared_right_sub,← mul_sub,AddCommGroup.sub_self]
theorem affine_control (c b : R) :
    LinearControl (fun x : Point => c*x.val+b) (fun _ => c) zeroModulus := by
  intro x y
  rw [affine_remainder,mag_zero]
  change 0 ≤ mag (y.val-x.val)*0
  rw [Semiring.mul_zero]; exact le_refl _
theorem square_remainder (x y : Point) :
    remainder squareCurve squareSlope x y=(y.val-x.val)*(y.val-x.val) := by
  have hp := product_error y.val x.val y.val x.val
  have hl : (x.val+x.val)*(y.val-x.val)=(y.val-x.val)*x.val+(y.val-x.val)*x.val := by
    rw [Semiring.right_distrib]; ac_rfl
  unfold remainder increment linear squareCurve squareSlope
  rw [← hp,hl,Semiring.add_assoc,AddCommGroup.add_sub_cancel]
theorem remainder_sub (F G g h : Point → R) (x y : Point) :
    remainder (fun t => F t-G t) (fun t => g t-h t) x y=
      remainder F g x y-remainder G h x y := by
  simp only [remainder,increment,linear,Ring.sub_eq_add_neg,Semiring.right_distrib,
    Semiring.left_distrib,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_add,AddCommGroup.neg_neg]
  simp only [Semiring.add_assoc,Semiring.add_comm,AddCommMonoid.add_left_comm,CommRing.mul_comm]
theorem peak_remainder (x y : Point) :
    remainder peakCurve peakSlope x y= -((y.val-x.val)*(y.val-x.val)) := by
  have hp : peakCurve (R := R)=(fun t : Point => t.val-squareCurve t) := by
    funext t; simp only [peakCurve,squareCurve,mul_sub,Semiring.mul_one]
  have hg : peakSlope (R := R)=(fun t : Point => 1-squareSlope t) := by
    funext t; simp only [peakSlope,squareSlope,Ring.sub_eq_add_neg,AddCommGroup.neg_add,Semiring.add_assoc]
  rw [hp,hg,remainder_sub,square_remainder]
  have ha : remainder (fun t : Point => t.val) (fun _ => 1) x y=0 := by
    simpa only [Semiring.one_mul,AddCommMonoid.add_zero] using affine_remainder (1:R) 0 x y
  rw [ha,Ring.sub_eq_add_neg,AddCommMonoid.zero_add]
theorem bowl_remainder (c : R) (x y : Point) :
    remainder (bowlCurve c) (bowlSlope c) x y=(y.val-x.val)*(y.val-x.val) := by
  have hp := product_error (y.val-c) (x.val-c) (y.val-c) (x.val-c)
  have hd : (y.val-c)-(x.val-c)=y.val-x.val := by
    simpa only [Ring.sub_eq_add_neg] using shared_right_sub y.val x.val (-c)
  rw [hd] at hp
  have hl : ((x.val-c)+(x.val-c))*(y.val-x.val)=
      (y.val-x.val)*(x.val-c)+(y.val-x.val)*(x.val-c) := by
    rw [Semiring.right_distrib]; ac_rfl
  unfold remainder increment linear bowlCurve bowlSlope
  rw [← hp,hl,Semiring.add_assoc,AddCommGroup.add_sub_cancel]
theorem square_control : LinearControl (squareCurve (R := R)) squareSlope identityModulus := by
  intro x y; rw [square_remainder,mag_mul]; exact le_refl _
theorem peak_control : LinearControl (peakCurve (R := R)) peakSlope identityModulus := by
  intro x y; rw [peak_remainder,mag_neg,mag_mul]; exact le_refl _
theorem bowl_control (c : R) : LinearControl (bowlCurve c) (bowlSlope c) identityModulus := by
  intro x y; rw [bowl_remainder,mag_mul]; exact le_refl _
theorem positive_constant_not_small (w : Modulus R) {c : R} (hc : 0 < c)
    (h : ∀ t, w.value t=c) : False := by
  obtain ⟨d,hd,hw⟩ := w.small c hc
  have hn := hw 0 (le_refl _) hd
  rw [h] at hn
  exact Preorder.lt_irrefl _ hn

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ActivationScore (cusp mid)
def quarter : UnitPoint Q := ⟨Q.mk ⟨1,4,by decide⟩,by decide,by decide⟩
def threeQuarters : UnitPoint Q := ⟨Q.mk ⟨3,4,by decide⟩,by decide,by decide⟩
def jumpDensity (x : UnitPoint Q) : Q := if x.val < mid then 1 else -1
def jumpPrimitive (x : UnitPoint Q) : Q := cusp x.val
def coarse : Partition leftEnd rightEnd := .cons (by decide) (.nil _)
def aligned : Partition leftEnd rightEnd := .cons (b := midpoint) (by decide) (.cons (by decide) (.nil _))

theorem jump_aligned_and_coarse :
    aligned.sum (linear jumpDensity)=increment jumpPrimitive leftEnd rightEnd ∧
    coarse.sum (linear jumpDensity) ≠ increment jumpPrimitive leftEnd rightEnd := by decide
theorem jump_opposite_slopes :
    increment jumpPrimitive quarter midpoint/(midpoint.val-quarter.val)=1 ∧
    increment jumpPrimitive midpoint threeQuarters/(threeQuarters.val-midpoint.val)= -1 := by decide
theorem jump_no_derivative : ¬ ∃ v, HasUnitDerivAt jumpPrimitive midpoint v :=
  cusp_unit_no_derivative
theorem jump_no_vanishing_control (g : UnitPoint Q → Q) (w : Modulus Q) :
    ¬ LinearControl jumpPrimitive g w := by
  intro h
  exact jump_no_derivative ⟨g midpoint,controlled_derivative jumpPrimitive g w h midpoint⟩
theorem peak_and_bowl_at_midpoint :
    peakSlope midpoint=0 ∧ bowlSlope mid midpoint=0 ∧
    remainder peakCurve peakSlope midpoint threeQuarters < 0 ∧
    0 < remainder (bowlCurve mid) (bowlSlope mid) midpoint threeQuarters := by decide

end F2FundamentalCalculus
