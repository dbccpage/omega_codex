/-!
# Peel one form: a null subspace of a symmetric trilinear Bool form is found one row at a time

Source: project Library note `cubic_fibres/SOLUTION.md` of 2026-11-17 (this repository's own
work; no legacy repository is read). Lean 4.33 core only.

Setting. Over F2 a cubic Boolean polynomial `p` has a third-difference form `T`, symmetric and
additive in each slot. A linear map `L` makes `p` quadratic on every fibre exactly when `T`
vanishes on `ker L` three times over (that equivalence is not carried here; it is checked by
exhaustion in the Rust test named in the DAG node). The question carried here: given `T` and
`k`, is there a subspace cut out by at most `k` additive forms on which `T` vanishes, and how is
one found without searching over all families of `k` forms?

Carrier. `V` is any type with a binary operation `add` and a list `elems` holding every element
(`Space`). Subspaces and forms are `V → Bool`. `T : V → V → V → Bool`.
* `Additive f`: `f (x + y) = xor (f x) (f y)`.
* `Closed S`: `S` is closed under `add`.
* `Trilinear T`: `T` is invariant under the two adjacent swaps and additive in the third slot.
  The alternating law `T x x y = false` is not used, so it is not assumed.
* `Null T S`: `T a b c = false` for all `a b c` in `S`.
* `cut S fs`: the points of `S` on which every form of the list `fs` is `false`.
* `Valid T S k`: some list of at most `k` additive forms cuts a `T`-null set out of `S`.
* `Peel T S k`: either `T` is null on `S`, or there are `p q c` in `S` with `T p q c = true`
  and `Peel T (S ∩ ker (T p q)) (k - 1)`. The forms used are rows `T p q` of `T` itself.

Theorems.
* `peel_sound`: `Peel T S k → Valid T S k` (for `Trilinear T`).
* `row_vanishing_on_null`: if `T` is null on `K ⊆ S` and not null on `S`, some row `T p q` with
  `p q` in `S` is `false` on all of `K` and `true` somewhere on `S`. Three-step descent, no
  dimension count.
* `row_through_kernel_point`: the same with `p = v` a given point of `K` at which the
  contraction `T v` is not zero on `S`. This is the step the search uses: one contraction at
  one point of `K` already holds a row that vanishes on `K`.
* `drop_one_form`: if an additive `f` is `false` on `cut S fs` and `true` somewhere on a closed
  `S`, then some list `fs'` shorter than `fs` cuts, out of `S ∩ ker f`, a subset of `cut S fs`.
  (Duality by exchange, with no coefficients and no dimension.)
* `peel_complete`: `Valid T S k → Peel T S k` for closed `S`.
* `peel_iff_valid`: the two together.
* Fixture `F3` (bit triples, `T = e1 e2 e3`): `Peel` holds at `k = 1`, fails at `k = 0`.

Not carried (recorded as an open obligation in the DAG): the count of candidates. By hand, a
point of `K` outside the radical lies in the span of any `k + 1` vectors independent modulo the
radical, and its contraction has rank at most `2 k`, so at most `2^(2 k) - 1` rows are tried.
That bound is what makes the search polynomial for fixed `k`; the theorems here show the search
is sound and complete, not how many rows it tries.

Layer: formal distinction and an operational specification of a search. No running time is
measured in Lean, and no claim is made for `k` growing with the number of variables.
-/

namespace Computation.PeelOneForm

/-- A carrier with one binary operation and a complete list of its elements. -/
structure Space (V : Type) where
  add : V → V → V
  elems : List V
  complete : ∀ x : V, x ∈ elems

variable {V : Type}

def Additive (sp : Space V) (f : V → Bool) : Prop :=
  ∀ x y, f (sp.add x y) = Bool.xor (f x) (f y)

def Closed (sp : Space V) (S : V → Bool) : Prop :=
  ∀ x y, S x = true → S y = true → S (sp.add x y) = true

structure Trilinear (sp : Space V) (T : V → V → V → Bool) : Prop where
  swap12 : ∀ a b c, T a b c = T b a c
  swap23 : ∀ a b c, T a b c = T a c b
  add3 : ∀ a b, Additive sp (T a b)

def Null (T : V → V → V → Bool) (S : V → Bool) : Prop :=
  ∀ a b c, S a = true → S b = true → S c = true → T a b c = false

/-- The points of `S` on which every form of `fs` is `false`. -/
def cut (S : V → Bool) (fs : List (V → Bool)) : V → Bool :=
  fun x => S x && fs.all (fun f => !f x)

def Valid (sp : Space V) (T : V → V → V → Bool) (S : V → Bool) (k : Nat) : Prop :=
  ∃ fs : List (V → Bool), fs.length ≤ k ∧ (∀ f, f ∈ fs → Additive sp f) ∧ Null T (cut S fs)

/-- The search tree: stop on a null set, or cut by one row of `T` and go on with one form fewer. -/
inductive Peel (T : V → V → V → Bool) : (V → Bool) → Nat → Prop
  | null {S : V → Bool} {k : Nat} : Null T S → Peel T S k
  | step {S : V → Bool} {k : Nat} (p q c : V) :
      S p = true → S q = true → S c = true → T p q c = true →
      Peel T (fun x => S x && !T p q x) k → Peel T S (k + 1)

theorem cut_nil (S : V → Bool) (x : V) : cut S [] x = S x := by
  simp [cut]

theorem cut_cons (S : V → Bool) (g : V → Bool) (fs : List (V → Bool)) (x : V) :
    cut S (g :: fs) x = cut (fun y => S y && !g y) fs x := by
  simp [cut, Bool.and_assoc]

theorem cut_true {S : V → Bool} {fs : List (V → Bool)} {x : V} :
    cut S fs x = true ↔ S x = true ∧ ∀ f, f ∈ fs → f x = false := by
  simp [cut, List.all_eq_true]

/-- Every Bool predicate on the carrier is `false` everywhere or `true` somewhere. -/
theorem all_false_or_some_true (sp : Space V) (p : V → Bool) :
    (∀ x, p x = false) ∨ (∃ x, p x = true) := by
  cases h : sp.elems.any p with
  | true =>
      right
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
      exact ⟨x, hx⟩
  | false =>
      left
      intro x
      have hx := List.any_eq_false.mp h x (sp.complete x)
      cases hp : p x with
      | false => rfl
      | true => exact absurd hp hx

theorem peel_sound (sp : Space V) {T : V → V → V → Bool} (hT : Trilinear sp T)
    {S : V → Bool} {k : Nat} (h : Peel T S k) : Valid sp T S k := by
  induction h with
  | null hn =>
      refine ⟨[], Nat.zero_le _, ?_, ?_⟩
      · intro f hf; cases hf
      · intro a b c ha hb hc
        rw [cut_nil] at ha hb hc
        exact hn a b c ha hb hc
  | step p q c _ _ _ _ _ ih =>
      obtain ⟨fs, hlen, hadd, hnull⟩ := ih
      refine ⟨T p q :: fs, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro f hf
        cases hf with
        | head => exact hT.add3 p q
        | tail _ hf' => exact hadd f hf'
      · intro a b c' ha hb hc
        rw [cut_cons] at ha hb hc
        exact hnull a b c' ha hb hc

/-- Three-step descent: a row of `T` that is `false` on a null set `K` and `true` somewhere. -/
theorem row_vanishing_on_null (sp : Space V) {T : V → V → V → Bool} (hT : Trilinear sp T)
    {S K : V → Bool} (hKS : ∀ x, K x = true → S x = true) (hK : Null T K)
    {a b c : V} (ha : S a = true) (hb : S b = true) (hc : S c = true) (habc : T a b c = true) :
    ∃ p q w, S p = true ∧ S q = true ∧ S w = true ∧ T p q w = true ∧
      ∀ x, K x = true → T p q x = false := by
  rcases all_false_or_some_true sp (fun x => K x && T a b x) with h1 | ⟨x, hx⟩
  · refine ⟨a, b, c, ha, hb, hc, habc, ?_⟩
    intro x hx
    have := h1 x
    simpa [hx] using this
  · have hxK : K x = true := by
      cases hk : K x with
      | true => rfl
      | false => simp [hk] at hx
    have hxT : T a b x = true := by simpa [hxK] using hx
    rcases all_false_or_some_true sp (fun y => K y && T a x y) with h2 | ⟨y, hy⟩
    · refine ⟨a, x, b, ha, hKS x hxK, hb, ?_, ?_⟩
      · rw [hT.swap23]; exact hxT
      · intro z hz
        have := h2 z
        simpa [hz] using this
    · have hyK : K y = true := by
        cases hk : K y with
        | true => rfl
        | false => simp [hk] at hy
      have hyT : T a x y = true := by simpa [hyK] using hy
      refine ⟨x, y, a, hKS x hxK, hKS y hyK, ha, ?_, ?_⟩
      · rw [hT.swap23, hT.swap12]; exact hyT
      · intro z hz
        exact hK x y z hxK hyK hz

/-- One contraction at a point `v` of the null set already holds a row that vanishes on it. -/
theorem row_through_kernel_point (sp : Space V) {T : V → V → V → Bool} (hT : Trilinear sp T)
    {S K : V → Bool} (hKS : ∀ x, K x = true → S x = true) (hK : Null T K)
    {v y c : V} (hv : K v = true) (hy : S y = true) (hc : S c = true) (hvyc : T v y c = true) :
    ∃ z w, S z = true ∧ S w = true ∧ T v z w = true ∧ ∀ x, K x = true → T v z x = false := by
  rcases all_false_or_some_true sp (fun x => K x && T v y x) with h1 | ⟨x, hx⟩
  · refine ⟨y, c, hy, hc, hvyc, ?_⟩
    intro x hx
    have := h1 x
    simpa [hx] using this
  · have hxK : K x = true := by
      cases hk : K x with
      | true => rfl
      | false => simp [hk] at hx
    have hxT : T v y x = true := by simpa [hxK] using hx
    refine ⟨x, y, hKS x hxK, hy, ?_, ?_⟩
    · rw [hT.swap23]; exact hxT
    · intro z hz
      exact hK v x z hv hxK hz

/-- Exchange: a form that is `false` on `cut S fs` and `true` somewhere on `S` replaces one of `fs`. -/
theorem drop_one_form (sp : Space V) {S : V → Bool} (hS : Closed sp S)
    {f : V → Bool} (hf : Additive sp f) :
    ∀ (fs : List (V → Bool)), (∀ g, g ∈ fs → Additive sp g) →
      (∀ x, cut S fs x = true → f x = false) → (∃ c, S c = true ∧ f c = true) →
      ∃ fs' : List (V → Bool), fs'.length < fs.length ∧ (∀ g, g ∈ fs' → Additive sp g) ∧
        ∀ x, S x = true → f x = false → (∀ g, g ∈ fs' → g x = false) →
          ∀ g, g ∈ fs → g x = false := by
  intro fs
  induction fs with
  | nil =>
      intro _ hvan ⟨c, hc, hfc⟩
      have := hvan c (by rw [cut_nil]; exact hc)
      rw [hfc] at this
      cases this
  | cons u rest ih =>
      intro hadd hvan hex
      have haddrest : ∀ g, g ∈ rest → Additive sp g := fun g hg => hadd g (List.mem_cons_of_mem u hg)
      rcases all_false_or_some_true sp (fun x => cut S rest x && f x) with hA | ⟨x0, hx0⟩
      · -- `f` already vanishes on `cut S rest`: recurse and keep `u`
        have hvan' : ∀ x, cut S rest x = true → f x = false := by
          intro x hx
          have := hA x
          simpa [hx] using this
        obtain ⟨rest', hlen, hadd', hsub⟩ := ih haddrest hvan' hex
        refine ⟨u :: rest', ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro g hg
          cases hg with
          | head => exact hadd u List.mem_cons_self
          | tail _ hg' => exact hadd' g hg'
        · intro x hx hfx hall g hg
          cases hg with
          | head => exact hall u List.mem_cons_self
          | tail _ hg' =>
              exact hsub x hx hfx (fun g' hg'' => hall g' (List.mem_cons_of_mem u hg'')) g hg'
      · -- some `x0` in `cut S rest` has `f x0 = true`; then `u x0 = true` and `u` is dropped
        have hx0c : cut S rest x0 = true := by
          cases hk : cut S rest x0 with
          | true => rfl
          | false => simp [hk] at hx0
        have hfx0 : f x0 = true := by simpa [hx0c] using hx0
        obtain ⟨hSx0, hrest0⟩ := cut_true.mp hx0c
        have hux0 : u x0 = true := by
          cases hu : u x0 with
          | true => rfl
          | false =>
              have hin : cut S (u :: rest) x0 = true := by
                apply cut_true.mpr
                refine ⟨hSx0, ?_⟩
                intro g hg
                cases hg with
                | head => exact hu
                | tail _ hg' => exact hrest0 g hg'
              have := hvan x0 hin
              rw [hfx0] at this
              cases this
        refine ⟨rest, ?_, haddrest, ?_⟩
        · simp only [List.length_cons]; omega
        · intro x hx hfx hall g hg
          cases hg with
          | tail _ hg' => exact hall g hg'
          | head =>
              cases hu : u x with
              | false => rfl
              | true =>
                  -- `x + x0` lies in `cut S (u :: rest)` but `f (x + x0) = true`
                  have hin : cut S (u :: rest) (sp.add x x0) = true := by
                    apply cut_true.mpr
                    refine ⟨hS x x0 hx hSx0, ?_⟩
                    intro g' hg'
                    cases hg' with
                    | head => rw [hadd u List.mem_cons_self, hu, hux0]; rfl
                    | tail _ hg'' =>
                        rw [haddrest g' hg'', hall g' hg'', hrest0 g' hg'']; rfl
                  have := hvan (sp.add x x0) hin
                  rw [hf, hfx, hfx0] at this
                  cases this

/-- `T` is null on `S`, or three points of `S` witness that it is not. -/
theorem null_or_witness (sp : Space V) (T : V → V → V → Bool) (S : V → Bool) :
    Null T S ∨ ∃ a b c, S a = true ∧ S b = true ∧ S c = true ∧ T a b c = true := by
  rcases all_false_or_some_true sp
      (fun a => S a && sp.elems.any (fun b => S b && sp.elems.any (fun c => S c && T a b c)))
    with h | ⟨a, ha⟩
  · left
    intro a b c ha hb hc
    have h1 := h a
    simp only [ha, Bool.true_and] at h1
    have h2 := List.any_eq_false.mp h1 b (sp.complete b)
    simp only [hb, Bool.true_and] at h2
    have h2' : (sp.elems.any (fun c => S c && T a b c)) = false := by
      cases hh : sp.elems.any (fun c => S c && T a b c) with
      | false => rfl
      | true => exact absurd hh h2
    have h3 := List.any_eq_false.mp h2' c (sp.complete c)
    simp only [hc, Bool.true_and] at h3
    cases hT : T a b c with
    | false => rfl
    | true => exact absurd hT h3
  · right
    have hSa : S a = true := by
      cases hk : S a with
      | true => rfl
      | false => simp [hk] at ha
    simp only [hSa, Bool.true_and] at ha
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
    have hSb : S b = true := by
      cases hk : S b with
      | true => rfl
      | false => simp [hk] at hb
    simp only [hSb, Bool.true_and] at hb
    obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hb
    have hSc : S c = true := by
      cases hk : S c with
      | true => rfl
      | false => simp [hk] at hc
    simp only [hSc, Bool.true_and] at hc
    exact ⟨a, b, c, hSa, hSb, hSc, hc⟩

theorem closed_cut_row (sp : Space V) {S : V → Bool} (hS : Closed sp S)
    {g : V → Bool} (hg : Additive sp g) : Closed sp (fun x => S x && !g x) := by
  intro x y hx hy
  have hx' : S x = true ∧ g x = false := by
    cases h1 : S x <;> cases h2 : g x <;> simp [h1, h2] at hx ⊢
  have hy' : S y = true ∧ g y = false := by
    cases h1 : S y <;> cases h2 : g y <;> simp [h1, h2] at hy ⊢
  simp only [hS x y hx'.1 hy'.1, hg x y, hx'.2, hy'.2]
  rfl

theorem peel_complete (sp : Space V) {T : V → V → V → Bool} (hT : Trilinear sp T) :
    ∀ (k : Nat) (S : V → Bool), Closed sp S → Valid sp T S k → Peel T S k := by
  intro k
  induction k with
  | zero =>
      intro S _ ⟨fs, hlen, _, hnull⟩
      have hfs : fs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hfs
      apply Peel.null
      intro a b c ha hb hc
      exact hnull a b c (by rw [cut_nil]; exact ha) (by rw [cut_nil]; exact hb)
        (by rw [cut_nil]; exact hc)
  | succ k ih =>
      intro S hS ⟨fs, hlen, hadd, hnull⟩
      rcases null_or_witness sp T S with hn | ⟨a, b, c, ha, hb, hc, habc⟩
      · exact Peel.null hn
      · have hKS : ∀ x, cut S fs x = true → S x = true := fun x hx => (cut_true.mp hx).1
        obtain ⟨p, q, w, hp, hq, hw, hpqw, hvan⟩ :=
          row_vanishing_on_null sp hT hKS hnull ha hb hc habc
        obtain ⟨fs', hlen', hadd', hsub⟩ :=
          drop_one_form sp hS (hT.add3 p q) fs hadd hvan ⟨w, hw, hpqw⟩
        apply Peel.step p q w hp hq hw hpqw
        apply ih _ (closed_cut_row sp hS (hT.add3 p q))
        refine ⟨fs', by omega, hadd', ?_⟩
        have hin : ∀ x, cut (fun x => S x && !T p q x) fs' x = true → cut S fs x = true := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := cut_true.mp hx
          have hx1' : S x = true ∧ T p q x = false := by
            cases h1 : S x <;> cases h2 : T p q x <;> simp [h1, h2] at hx1 ⊢
          exact cut_true.mpr ⟨hx1'.1, hsub x hx1'.1 hx1'.2 hx2⟩
        intro a' b' c' ha' hb' hc'
        exact hnull a' b' c' (hin a' ha') (hin b' hb') (hin c' hc')

/-- A null set cut out by at most `k` additive forms exists iff peeling `k` rows of `T` finds one. -/
theorem peel_iff_valid (sp : Space V) {T : V → V → V → Bool} (hT : Trilinear sp T)
    {S : V → Bool} (hS : Closed sp S) (k : Nat) : Valid sp T S k ↔ Peel T S k :=
  ⟨peel_complete sp hT k S hS, peel_sound sp hT⟩

/-! ## Fixture: bit triples and `T = e1 e2 e3` -/

/-- Bit triples under componentwise xor. -/
def F3 : Space (Bool × Bool × Bool) where
  add := fun x y => (Bool.xor x.1 y.1, Bool.xor x.2.1 y.2.1, Bool.xor x.2.2 y.2.2)
  elems := [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  complete := by
    intro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide

/-- The third-difference form of `x1 x2 x3`: the permanent of the three rows. -/
def det3 (u v w : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (u.1 && v.2.1 && w.2.2) (u.1 && v.2.2 && w.2.1))
    (Bool.xor (u.2.1 && v.1 && w.2.2) (u.2.1 && v.2.2 && w.1)))
    (Bool.xor (u.2.2 && v.1 && w.2.1) (u.2.2 && v.2.1 && w.1))

theorem det3_trilinear : Trilinear F3 det3 where
  swap12 := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
    revert a1 a2 a3 b1 b2 b3 c1 c2 c3; decide
  swap23 := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
    revert a1 a2 a3 b1 b2 b3 c1 c2 c3; decide
  add3 := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
    revert a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3; decide

def whole : Bool × Bool × Bool → Bool := fun _ => true

theorem whole_closed : Closed F3 whole := fun _ _ _ _ => rfl

theorem det3_not_null : ¬ Null det3 whole := by
  intro h
  have := h (true, false, false) (false, true, false) (false, false, true) rfl rfl rfl
  cases this

/-- One row suffices: cut by the row at `e1, e2`, which is the third coordinate. -/
theorem det3_peel_one : Peel det3 whole 1 := by
  apply Peel.step (true, false, false) (false, true, false) (false, false, true) rfl rfl rfl rfl
  apply Peel.null
  intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
  revert a1 a2 a3 b1 b2 b3 c1 c2 c3; decide

theorem det3_valid_one : Valid F3 det3 whole 1 :=
  peel_sound F3 det3_trilinear det3_peel_one

/-- No form at all does not suffice. -/
theorem det3_not_valid_zero : ¬ Valid F3 det3 whole 0 := by
  intro h
  have hp := peel_complete F3 det3_trilinear 0 whole whole_closed h
  cases hp with
  | null hn => exact det3_not_null hn

end Computation.PeelOneForm
