import Recovery.Distances

/-! FL317–318, FL324–325. The alternative below is proved by eliminating
one table column at a time. A weight vector acts on a column by evaluation,
so repeated samples add and neither dual support needs an enumeration order. -/
namespace Recovered.Energy
open Lean.Grind.OrderedRing
open Classical
variable {X K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

abbrev Col (X K : Type) := X → K
abbrev Weight (X K : Type) := Col X K → K

/-- Conic sums of evaluations. On the affine side also allow negative generators. -/
inductive SumOn (S : X → Prop) (signed : Bool) : Weight X K → Prop
  | zero : SumOn S signed (fun _ => 0)
  | point (x) (h : S x) : SumOn S signed (fun f => f x)
  | negative (x) (h : S x) (s : signed = true) : SumOn S signed (fun f => -f x)
  | combine {u v} (hu : SumOn S signed u) (hv : SumOn S signed v)
      (a b : K) (ha : 0 < a) (hb : 0 < b) :
      SumOn S signed (fun f => a * u f + b * v f)

def one : Col X K := fun _ => 1
def nil : Col X K := fun _ => 0
def add (g : Col X K) (t : K) (f : Col X K) : Col X K := fun x => g x + t * f x

variable {S : X → Prop} {signed : Bool} {u : Weight X K}

theorem linear (h : SumOn S signed u) (g f : Col X K) (t : K) :
    u (add g t f) = u g + t * u f := by
  induction h <;> unfold add at * <;> grind

theorem at_zero (h : SumOn S signed u) : u nil = 0 := by
  induction h <;> unfold nil at * <;> grind

theorem vanishes (h : SumOn S signed u) {g : Col X K} (hg : ∀ x, S x → g x = 0) :
    u g = 0 := by
  induction h <;> grind

theorem positive (h : SumOn S false u) {g : Col X K} (hg : ∀ x, S x → 0 < g x) :
    (u one = 0 ∧ u g = 0) ∨ 0 < u g := by
  generalize eq : false = s at h
  induction h with
  | zero => exact .inl ⟨rfl,rfl⟩
  | point x hx => exact .inr (hg x hx)
  | negative => grind
  | combine _ _ a b ha hb ih jh =>
    rcases ih with h | h <;> rcases jh with j | j
    · left; grind
    · have := mul_pos hb j
      right; dsimp only; rw [h.2]; grind
    · have := mul_pos ha h
      right; dsimp only; rw [j.2]; grind
    · have := mul_pos ha h
      have := mul_pos hb j
      right; grind

structure Row (D : X → Prop) (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] where
  out : Weight X K
  inside : Weight X K
  ho : SumOn (fun x => ¬ D x) false out
  hi : SumOn D true inside

variable {D : X → Prop}

def Row.val (r : Row D K) (f : Col X K) := r.out f - r.inside f
def Row.mass (r : Row D K) := r.out one
def Row.Sat (r : Row D K) (g : Col X K) := r.mass ≤ r.val g

theorem Row.add_val (r : Row D K) (g f : Col X K) (t : K) :
    r.val (add g t f) = r.val g + t * r.val f := by
  unfold val
  rw [linear r.ho, linear r.hi]
  grind

def mix (r s : Row D K) (a b : K) (ha : 0 < a) (hb : 0 < b) : Row D K :=
  ⟨fun f => a * r.out f + b * s.out f, fun f => a * r.inside f + b * s.inside f,
   .combine r.ho s.ho a b ha hb, .combine r.hi s.hi a b ha hb⟩

theorem mix_val (r s : Row D K) (a b : K) (ha : 0 < a) (hb : 0 < b) (f : Col X K) :
    (mix r s a b ha hb).val f = a * r.val f + b * s.val f := by
  unfold mix Row.val
  grind

def Row.bound (r : Row D K) (g f : Col X K) := (r.mass - r.val g) / r.val f

theorem Row.tight (r : Row D K) (g f : Col X K) (h : r.val f ≠ 0) :
    r.val g + r.bound g f * r.val f = r.mass := by
  unfold bound
  grind

theorem inc {a b c : K} (h : a ≤ b) (p : 0 < c) : a*c ≤ b*c := by
  have := mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ c by grind)
  grind

/-- Eliminate t from a finite list of constraints on g + t f.
Each new row is a positive combination with zero f-coordinate. -/
noncomputable def pairs (r s : Row D K) (f : Col X K) : List (Row D K) :=
  if h : 0 < r.val f ∧ s.val f < 0 then
    [mix r s (-s.val f) (r.val f) (by grind) h.1]
  else []

noncomputable def reduce (rs : List (Row D K)) (f : Col X K) :=
  rs.filter (fun r => decide (r.val f = 0)) ++
  rs.flatMap fun r => rs.flatMap fun s => pairs r s f

theorem reduce_zero (rs : List (Row D K)) (f g : Col X K)
    (h : g = f ∨ ∀ r ∈ rs, r.val g = 0) :
    ∀ r ∈ reduce rs f, r.val g = 0 := by
  intro u hu
  rcases List.mem_append.mp hu with hz | hp
  · obtain ⟨m, z⟩ := List.mem_filter.mp hz
    exact h.elim (fun e => e.symm ▸ of_decide_eq_true z) (fun a => a _ m)
  obtain ⟨r, hr, t⟩ := List.mem_flatMap.mp hp
  obtain ⟨s, hs, p⟩ := List.mem_flatMap.mp t
  unfold pairs at p
  split at p
  · obtain rfl := List.mem_singleton.mp p
    rw [mix_val]
    rcases h with rfl | h
    · grind
    · rw [h r hr, h s hs]
      grind
  · contradiction

theorem compatible (rs : List (Row D K)) (g f : Col X K)
    (ok : ∀ r ∈ reduce rs f, r.Sat g) (r s : Row D K) (hr : r ∈ rs) (hs : s ∈ rs)
    (p : 0 < r.val f) (n : s.val f < 0) : r.bound g f ≤ s.bound g f := by
  have neg : 0 < -s.val f := by grind
  have h := ok (mix r s (-s.val f) (r.val f) neg p) (List.mem_append.mpr
    (.inr (List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨s,hs,by simp [pairs,p,n]⟩⟩)))
  unfold Row.Sat at h
  rw [mix_val] at h
  change (-s.val f) * r.mass + r.val f * s.mass ≤ _ at h
  have ht := r.tight g f (by grind)
  have hu := s.tight g f (by grind)
  rw [← ht, ← hu] at h
  apply Classical.byContradiction
  intro bad
  have := mul_lt_mul_of_pos_right (show s.bound g f < r.bound g f by grind) (mul_pos p neg)
  grind

theorem between {I : Type} (v : I → K) (lo hi : List I)
    (h : ∀ i ∈ lo, ∀ j ∈ hi, v i ≤ v j) :
    ∃ t, (∀ i ∈ lo, v i ≤ t) ∧ ∀ j ∈ hi, t ≤ v j := by
  by_cases e : lo = []
  · subst lo
    by_cases e : hi = []
    · exact ⟨0, by simp, by simp [e]⟩
    obtain ⟨i, _, m⟩ := Distances.least v hi e
    exact ⟨v i, by simp, m⟩
  obtain ⟨i, hi', m⟩ := Distances.least (fun i => -v i) lo e
  exact ⟨v i, fun j hj => by have := m j hj; grind, h i hi'⟩

theorem lift_solution (rs : List (Row D K)) (g f : Col X K)
    (ok : ∀ r ∈ reduce rs f, r.Sat g) :
    ∃ t, ∀ r ∈ rs, r.Sat (add g t f) := by
  obtain ⟨t, lo, hi⟩ := between (fun r : Row D K => r.bound g f)
    (rs.filter fun r => decide (0 < r.val f)) (rs.filter fun r => decide (r.val f < 0))
    (by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact fun r hr s hs => compatible rs g f ok r s hr.1 hs.1 hr.2 hs.2)
  refine ⟨t, fun r hr => ?_⟩
  unfold Row.Sat
  rw [Row.add_val]
  by_cases z : r.val f = 0
  · have h := ok r (List.mem_append.mpr (.inl (by simp [hr,z])))
    unfold Row.Sat at h
    rw [z]
    grind
  have := r.tight g f z
  by_cases p : 0 < r.val f
  · have := inc (lo r (by simp [hr,p])) p
    grind
  · have n : r.val f < 0 := by grind
    have := inc (hi r (by simp [hr,n])) (show 0 < -r.val f by grind)
    grind

inductive Span : List (Col X K) → Col X K → Prop
  | zero : Span [] nil
  | step {F g} (f : Col X K) (t : K) (h : Span F g) : Span (f :: F) (add g t f)

/-- Either a linear combination satisfies all rows or their positive combinations
produce an impossible constant inequality. Each elimination removes a column. -/
theorem alternative (F : List (Col X K)) (rs : List (Row D K)) :
    (∃ g, Span F g ∧ ∀ r ∈ rs, r.Sat g) ∨
    (∃ r : Row D K, 0 < r.mass ∧ ∀ f, (f ∈ F ∨ ∀ s ∈ rs, s.val f = 0) → r.val f = 0) := by
  induction F generalizing rs with
  | nil =>
    by_cases h : ∃ r ∈ rs, 0 < r.mass
    · obtain ⟨r, hr, pos⟩ := h
      exact .inr ⟨r,pos,fun _ a => a.elim (by simp) (fun z => z _ hr)⟩
    left
    refine ⟨nil, .zero, fun r hr => ?_⟩
    have n : ¬ 0 < r.mass := fun p => h ⟨r,hr,p⟩
    unfold Row.Sat Row.val
    rw [at_zero r.ho, at_zero r.hi]
    grind
  | cons f F ih =>
    rcases ih (reduce rs f) with ⟨g, hg, ok⟩ | ⟨r,p,z⟩
    · obtain ⟨t, ht⟩ := lift_solution rs g f ok
      exact .inl ⟨_, .step f t hg, ht⟩
    · right
      refine ⟨r,p,fun g h => z g ?_⟩
      rcases h with m | zero
      · rcases List.mem_cons.mp m with eq | tail
        · exact .inr (reduce_zero rs f g (.inl eq))
        · exact .inl tail
      · exact .inr (reduce_zero rs f g (.inr zero))

def Exact (D : X → Prop) (g : Col X K) :=
  (∀ x, D x → g x = 0) ∧ ∀ x, ¬ D x → 0 < g x

/-- The two normalized measures agree on all observed columns. The outside
measure is convex, while the inside measure may have signed coefficients. -/
def Balance (F : List (Col X K)) (r : Row D K) :=
  r.mass = 1 ∧ r.inside one = 1 ∧ ∀ f ∈ F, r.val f = 0

theorem descent (F B : List (Col X K)) (r : Row D K) :
    Balance (F ++ B) r ↔ Balance F r ∧ ∀ f ∈ B, r.val f = 0 := by
  simp only [Balance, List.forall_mem_append]
  grind

theorem excludes (F : List (Col X K)) (r : Row D K) (b : Balance F r)
    (g : Col X K) (sp : Span (one :: F) g) (e : Exact D g) : False := by
  have h (L : List (Col X K)) (u) (s : Span L u) (z : ∀ f ∈ L, r.val f = 0) :
      r.val u = 0 := by
    induction s with
    | zero =>
      unfold Row.val
      rw [at_zero r.ho, at_zero r.hi]
      grind
    | step f t _ ih =>
      rw [Row.add_val, ih (fun a ha => z a (by simp [ha])), z f (by simp)]
      grind
  have m : r.out one = 1 := b.1
  have zero := h _ _ sp (List.forall_mem_cons.mpr
    ⟨by unfold Row.val; rw [m, b.2.1]; grind, b.2.2⟩)
  unfold Row.val at zero
  rw [vanishes r.hi e.1] at zero
  have := positive r.ho e.2
  have : (0 : K) < 1 := zero_lt_one
  grind

noncomputable def constraints (D : X → Prop) (x : X) : List (Row D K) :=
  if hx : D x then
    [⟨_, _, .zero, .point x hx⟩, ⟨_, _, .zero, .negative x hx rfl⟩]
  else [⟨_, _, .point x hx, .zero⟩]

theorem normalize (F : List (Col X K)) (r : Row D K) (p : 0 < r.mass)
    (h : ∀ f ∈ one :: F, r.val f = 0) :
    ∃ s : Row D K, Balance F s ∧ ∀ f, r.val f = 0 → s.val f = 0 := by
  have hp : 0 < r.mass⁻¹ := by
    have e := Lean.Grind.Field.mul_inv_cancel (show r.mass ≠ 0 by grind)
    have : (0 : K) < 1 := zero_lt_one
    apply Classical.byContradiction
    intro n
    have := mul_nonneg (show 0 ≤ r.mass by grind) (show 0 ≤ -r.mass⁻¹ by grind)
    grind
  let z : Row D K := ⟨_, _, .zero, .zero⟩
  let s := mix r z r.mass⁻¹ 1 hp zero_lt_one
  have m : s.mass = 1 := by
    change r.mass⁻¹ * r.mass + 1 * 0 = 1
    grind
  have eq (f) (hf : r.val f = 0) : s.val f = 0 := by
    have zz : z.val f = 0 := by change (0 : K) - 0 = 0; grind
    unfold s
    rw [mix_val, hf, zz]
    grind
  refine ⟨s, ⟨m, ?_, fun f hf => eq f (h f (by simp [hf]))⟩, eq⟩
  have := eq one (h one (by simp))
  unfold Row.val at this
  unfold Row.mass at m
  grind

/-- Finite affine synthesis. The leading constant models an intercept, available
from a complete one-hot block. No separation oracle is assumed. -/
theorem synthesis (D : X → Prop) (xs : List X) (all : ∀ x, x ∈ xs)
    (F : List (Col X K)) :
    (∃ g, Span (one :: F) g ∧ Exact D g) ↔ ¬ ∃ r : Row D K, Balance F r := by
  constructor
  · rintro ⟨g, s, e⟩ ⟨r,b⟩
    exact excludes F r b g s e
  intro no
  rcases alternative (one :: F) (xs.flatMap (constraints D)) with ⟨g,s,h⟩ | ⟨r,p,z⟩
  · have valid (x) : ∀ r ∈ constraints D x, r.Sat g :=
      fun r hr => h r (List.mem_flatMap.mpr ⟨x,all x,hr⟩)
    refine ⟨g,s,?_,?_⟩
    · intro x hx
      have := valid x
      simp only [constraints, dite_eq_left hx, List.forall_mem_cons, Row.Sat,
        Row.val, Row.mass] at this
      grind
    · intro x hx
      have := valid x
      simp only [constraints, dite_eq_right hx, List.forall_mem_cons, Row.Sat,
        Row.val, Row.mass, one] at this
      have : (0 : K) < 1 := zero_lt_one
      grind
  · obtain ⟨u,b,_⟩ := normalize F r p (fun f hf => z f (.inl hf))
    exact absurd ⟨u,b⟩ no

/-- An exposed face specified on the generating points. Linearity transports
the minimum to their convex hull. The whole polytope is allowed. -/
def Exposed (D : X → Prop) (F : List (Col X K)) :=
  ∃ g a, Span F g ∧ (∀ x, D x → g x = a) ∧ ∀ x, ¬ D x → a < g x

theorem exposed_iff (D : X → Prop) (F : List (Col X K)) :
    Exposed D F ↔ ∃ g, Span (one :: F) g ∧ Exact D g := by
  constructor
  · rintro ⟨g,a,s,e,p⟩
    refine ⟨_, .step one (-a) s, ?_, ?_⟩
    · intro x hx
      have := e x hx
      unfold add one
      grind
    · intro x hx
      have := p x hx
      unfold add one
      grind
  · rintro ⟨_,s,e,p⟩
    cases s with
    | step f t h =>
      unfold add one at e p
      exact ⟨_, -t, h, fun x hx => by have := e x hx; grind,
        fun x hx => by have := p x hx; grind⟩

end Recovered.Energy
