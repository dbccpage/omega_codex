/-!
# Changes of representation: alignments, elimination, auxiliary variables

Keys C13-050, C13-057, C13-058 (paper claim ANHYP-04), C14-064 (upper bound only), and the
`K_{1,4}` elimination certificate of `convergence_001.md` (Example G.2).  Core Lean only.
`Classical` choice is used in `nonconstant_invariant_iff`.
-/

namespace Recovered.Representation

/-! ## Alignment invariance -/

structure Iso (X Y : Type) where
  to : X → Y
  inv : Y → X
  left : ∀ x, inv (to x) = x
  right : ∀ y, to (inv y) = y

def Iso.refl (X : Type) : Iso X X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Iso.symm {X Y : Type} (e : Iso X Y) : Iso Y X := ⟨e.inv, e.to, e.right, e.left⟩

def Iso.trans {X Y Z : Type} (e : Iso X Y) (f : Iso Y Z) : Iso X Z :=
  ⟨fun x => f.to (e.to x), fun z => e.inv (f.inv z),
    fun x => by simp only [f.left, e.left], fun z => by simp only [e.right, f.right]⟩

theorem Iso.ext {X Y : Type} {e f : Iso X Y} (h : ∀ x, e.to x = f.to x) : e = f := by
  obtain ⟨et, ei, el, er⟩ := e
  obtain ⟨ft, fi, fl, fr⟩ := f
  have ht : et = ft := funext h
  subst ht
  have hi : ei = fi := funext fun y => by
    have := congrArg fi (er y)
    rw [fl] at this
    exact this
  subst hi
  rfl

/-- Invariance under independent relabelings of the two label sets. -/
def AlignmentInvariant {X Y V : Type} (verdict : Iso X Y → V) : Prop :=
  ∀ (σ : Iso X X) (τ : Iso Y Y) (a : Iso X Y), verdict (σ.symm.trans (a.trans τ)) = verdict a

/-- Independent relabelings are transitive on alignments, so an invariant verdict is constant. -/
theorem invariant_verdict_constant {X Y V : Type} (verdict : Iso X Y → V)
    (h : AlignmentInvariant verdict) (a b : Iso X Y) : verdict a = verdict b := by
  have e : (Iso.refl X).symm.trans (a.trans (a.symm.trans b)) = b :=
    Iso.ext fun x => by
      show b.to (a.inv (a.to x)) = b.to x
      rw [a.left]
  rw [← h (Iso.refl X) (a.symm.trans b) a, e]

def swapBool : Iso Bool Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- `n = 2`: the straight and the crossed alignment receive the same invariant verdict. -/
theorem two_alignments_same_verdict {V : Type} (verdict : Iso Bool Bool → V)
    (h : AlignmentInvariant verdict) : verdict (Iso.refl Bool) = verdict swapBool :=
  invariant_verdict_constant verdict h _ _

/-- Independence is needed: relabeling both sides *together* keeps a nonconstant verdict. -/
theorem simultaneous_relabeling_counterexample :
    ∃ verdict : Iso Bool Bool → Bool,
      (∀ σ a : Iso Bool Bool, verdict (σ.symm.trans (a.trans σ)) = verdict a) ∧
        verdict (Iso.refl Bool) ≠ verdict swapBool := by
  refine ⟨fun a => a.to false == false, fun σ a => ?_, by decide⟩
  have inj : ∀ {x y : Bool}, a.to x = a.to y → x = y := fun {x y} e => by
    have := congrArg a.inv e
    rwa [a.left, a.left] at this
  have key : (σ.to (a.to (σ.inv false)) = false) ↔ (a.to false = false) := by
    have h1 := σ.right false
    have h2 := σ.right true
    have hne : a.to false ≠ a.to true := fun e => Bool.noConfusion (inj e)
    cases hf : σ.inv false <;> cases ht : σ.inv true <;> rw [hf] at h1 <;> rw [ht] at h2
    · exact absurd (h1.symm.trans h2) Bool.false_ne_true
    · have : ∀ z, σ.to z = z := fun z => by cases z <;> assumption
      rw [this]
    · have : ∀ z, σ.to z = !z := fun z => by cases z <;> assumption
      rw [this]
      revert hne
      cases a.to false <;> cases a.to true <;> simp
    · exact absurd (h1.symm.trans h2) Bool.false_ne_true
  show (σ.to (a.to (σ.inv false)) == false) = (a.to false == false)
  rw [Bool.eq_iff_iff]
  simpa using key

/-! ### Restricted relabelings (C13-057, C13-058) -/

section Restricted

variable {X Y V : Type}

def Moves (H : (X → X) → Prop) (x x' : X) : Prop := ∃ h, H h ∧ h x = x'

def Invariant (H : (X → X) → Prop) (K : (Y → Y) → Prop) (C : X → Y → V) : Prop :=
  ∀ h k, H h → K k → ∀ x y, C (h x) (k y) = C x y

/-- With the identity among the allowed relabelings on each side, the invariant joint verdicts
are exactly the functions of the pair of orbit labels. -/
theorem invariant_iff_orbit_function (H : (X → X) → Prop) (K : (Y → Y) → Prop)
    (hH : H id) (hK : K id) (C : X → Y → V) :
    Invariant H K C ↔
      ∃ C' : Quot (Moves H) → Quot (Moves K) → V, ∀ x y, C x y = C' (Quot.mk _ x) (Quot.mk _ y) := by
  constructor
  · intro inv
    have right : ∀ x y y', Moves K y y' → C x y = C x y' := by
      intro x y y' ⟨k, hk, e⟩
      rw [← e]; exact (inv id k hH hk x y).symm
    have left : ∀ x x' y, Moves H x x' → C x y = C x' y := by
      intro x x' y ⟨h, hh, e⟩
      rw [← e]; exact (inv h id hh hK x y).symm
    refine ⟨fun p q => Quot.lift (fun x => Quot.lift (C x) (right x) q) (fun x x' m => ?_) p,
      fun x y => rfl⟩
    induction q using Quot.ind
    exact left x x' _ m
  · intro ⟨C', e⟩ h k hh hk x y
    rw [e, e, ← Quot.sound (show Moves H x (h x) from ⟨h, hh, rfl⟩),
      ← Quot.sound (show Moves K y (k y) from ⟨k, hk, rfl⟩)]

/-- A nonconstant invariant verdict exists iff one side has at least two orbits. -/
theorem nonconstant_invariant_iff [Nonempty X] [Nonempty Y]
    (H : (X → X) → Prop) (K : (Y → Y) → Prop) (hH : H id) (hK : K id) :
    (∃ C : X → Y → Bool, Invariant H K C ∧ ∃ x y x' y', C x y ≠ C x' y') ↔
      (∃ x x' : X, Quot.mk (Moves H) x ≠ Quot.mk (Moves H) x') ∨
        (∃ y y' : Y, Quot.mk (Moves K) y ≠ Quot.mk (Moves K) y') := by
  classical
  constructor
  · intro ⟨C, inv, x, y, x', y', ne⟩
    obtain ⟨C', e⟩ := (invariant_iff_orbit_function H K hH hK C).mp inv
    by_cases hx : Quot.mk (Moves H) x = Quot.mk (Moves H) x'
    · by_cases hy : Quot.mk (Moves K) y = Quot.mk (Moves K) y'
      · exact absurd (by rw [e, e, hx, hy]) ne
      · exact Or.inr ⟨y, y', hy⟩
    · exact Or.inl ⟨x, x', hx⟩
  · intro h
    rcases h with ⟨x, x', ne⟩ | ⟨y, y', ne⟩
    · obtain ⟨y⟩ := ‹Nonempty Y›
      refine ⟨fun a _ => decide (Quot.mk (Moves H) a = Quot.mk _ x), ?_, x, y, x', y, ?_⟩
      · exact (invariant_iff_orbit_function H K hH hK _).mpr
          ⟨fun p _ => decide (p = Quot.mk _ x), fun _ _ => rfl⟩
      · simp [Ne.symm ne]
    · obtain ⟨x⟩ := ‹Nonempty X›
      refine ⟨fun _ b => decide (Quot.mk (Moves K) b = Quot.mk _ y), ?_, x, y, x, y', ?_⟩
      · exact (invariant_iff_orbit_function H K hH hK _).mpr
          ⟨fun _ q => decide (q = Quot.mk _ y), fun _ _ => rfl⟩
      · simp [Ne.symm ne]

/-- A shared invariant mark gives a joint verdict that reads both inputs. -/
theorem same_mark_invariant {M : Type} [DecidableEq M] (mX : X → M) (mY : Y → M)
    (H : (X → X) → Prop) (K : (Y → Y) → Prop)
    (hH : ∀ h, H h → ∀ x, mX (h x) = mX x) (hK : ∀ k, K k → ∀ y, mY (k y) = mY y) :
    Invariant H K (fun x y => decide (mX x = mY y)) := by
  intro h k hh hk x y
  dsimp only
  rw [hH h hh, hK k hk]

end Restricted

/-- "Orbits are nontrivial" is not enough for a nonconstant invariant: here the single orbit has
two points and every invariant verdict is constant. -/
theorem nontrivial_orbit_only_constants {V : Type} (C : Bool → Bool → V)
    (inv : Invariant (fun h : Bool → Bool => h = id ∨ h = not)
      (fun k : Bool → Bool => k = id ∨ k = not) C) (x y x' y' : Bool) : C x y = C x' y' := by
  have pick : ∀ a b : Bool, ∃ h : Bool → Bool, (h = id ∨ h = not) ∧ h a = b := by
    intro a b
    by_cases e : a = b
    · exact ⟨id, Or.inl rfl, e⟩
    · refine ⟨not, Or.inr rfl, ?_⟩
      cases a <;> cases b <;> simp at e ⊢
  obtain ⟨h, hh, ex⟩ := pick x x'
  obtain ⟨k, hk, ey⟩ := pick y y'
  rw [← ex, ← ey, inv h k hh hk]

/-! ### All bridges (C13-050) -/

def swap {X : Type} [DecidableEq X] (a b x : X) : X := if x = a then b else if x = b then a else x

theorem swap_swap {X : Type} [DecidableEq X] (a b x : X) : swap a b (swap a b x) = x := by
  unfold swap
  by_cases h1 : x = a
  · subst h1; by_cases h2 : b = x <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

def swapIso {X : Type} [DecidableEq X] (a b : X) : Iso X X :=
  ⟨swap a b, swap a b, swap_swap a b, swap_swap a b⟩

/-- With all independent permutations allowed, every invariant joint verdict is constant. -/
theorem all_permutations_constant {X Y V : Type} [DecidableEq X] [DecidableEq Y] (C : X → Y → V)
    (inv : ∀ (σ : Iso X X) (τ : Iso Y Y) x y, C (σ.to x) (τ.to y) = C x y) (x x' : X) (y y' : Y) :
    C x y = C x' y' := by
  have e := inv (swapIso x x') (swapIso y y') x y
  have hx : (swapIso x x').to x = x' := by simp [swapIso, swap]
  have hy : (swapIso y y').to y = y' := by simp [swapIso, swap]
  rw [hx, hy] at e
  exact e.symm

/-- If the second report has a collision, then `f` is recoverable from both reports under every
bijective bridge iff the first report alone already determines it. -/
theorem all_bridges_collapse {X P Q O : Type} [DecidableEq X] (r₁ : X → P) (r₂ : X → Q) (f : X → O)
    (collide : ∃ y y', y ≠ y' ∧ r₂ y = r₂ y') :
    (∀ β : Iso X X, ∀ x x', r₁ x = r₁ x' → r₂ (β.to x) = r₂ (β.to x') → f x = f x') ↔
      ∀ x x', r₁ x = r₁ x' → f x = f x' := by
  constructor
  · intro h x x' e
    by_cases hx : x = x'
    · rw [hx]
    obtain ⟨y, y', hy, er⟩ := collide
    have ht : swap x y x' ≠ y := by
      intro c
      have h1 : swap x y x = y := by simp [swap]
      have := congrArg (swap x y) (c.trans h1.symm)
      rw [swap_swap, swap_swap] at this
      exact hx this.symm
    refine h ((swapIso x y).trans (swapIso (swap x y x') y')) x x' e ?_
    have b1 : swap (swap x y x') y' (swap x y x) = y := by
      have h1 : swap x y x = y := by simp [swap]
      rw [h1]
      unfold swap at ht ⊢
      rw [ite_eq_right (Ne.symm ht), ite_eq_right hy]
    have b2 : swap (swap x y x') y' (swap x y x') = y' := by
      generalize swap x y x' = t
      simp [swap]
    show r₂ (swap (swap x y x') y' (swap x y x)) = r₂ (swap (swap x y x') y' (swap x y x'))
    rw [b1, b2, er]
  · intro h β x x' e _
    exact h x x' e

/-- The collision is needed: with an injective second report every bridge recovers `f`. -/
theorem all_bridges_injective_counterexample :
    (∀ β : Iso Bool Bool, ∀ x x' : Bool, (fun _ => ()) x = (fun _ => ()) x' →
        id (β.to x) = id (β.to x') → id x = id x') ∧
      ¬ ∀ x x' : Bool, (fun _ => ()) x = (fun _ => ()) x' → id x = id x' := by
  refine ⟨fun β x x' _ e => ?_, fun h => Bool.noConfusion (h false true rfl)⟩
  have := congrArg β.inv e
  simpa [β.left] using this

/-! ## Elimination leaves the pairwise language: the star `K_{1,4}` -/

def dist (a b : Int) : Int := max (a - b) (b - a)

/-- Energy of the star with leaves `a b c d` and centre `z`. -/
def star (a b c d z : Int) : Int := dist a z + dist b z + dist c z + dist d z

/-- The three four-body terms. -/
def eff (a b c d : Int) : Int :=
  max (max (dist (a + b) (c + d)) (dist (a + c) (b + d))) (dist (a + d) (b + c))

/-- Eliminating the centre gives exactly `eff`: it is a lower bound and it is attained. -/
theorem star_eliminated (a b c d : Int) :
    (∀ z, eff a b c d ≤ star a b c d z) ∧ ∃ z, star a b c d z = eff a b c d := by
  have lower : ∀ z, eff a b c d ≤ star a b c d z := fun z => by
    simp only [eff, star, dist]; omega
  refine ⟨lower, max (min a b) (min c d), Int.le_antisymm ?_ (lower _)⟩
  have t1 : (a + b) - (c + d) ≤ eff a b c d := by simp only [eff, dist]; omega
  have t2 : (c + d) - (a + b) ≤ eff a b c d := by simp only [eff, dist]; omega
  have t3 : (a + c) - (b + d) ≤ eff a b c d := by simp only [eff, dist]; omega
  have t4 : (b + d) - (a + c) ≤ eff a b c d := by simp only [eff, dist]; omega
  have t5 : (a + d) - (b + c) ≤ eff a b c d := by simp only [eff, dist]; omega
  have t6 : (b + c) - (a + d) ≤ eff a b c d := by simp only [eff, dist]; omega
  generalize eff a b c d = E at *
  rcases Int.le_total a b with h1 | h1 <;> rcases Int.le_total c d with h2 | h2 <;>
    (first | rw [Int.min_eq_left h1] | rw [Int.min_eq_right h1]) <;>
    (first | rw [Int.min_eq_left h2] | rw [Int.min_eq_right h2]) <;>
    simp only [star, dist] <;> omega

/-- No pairwise energy on the four leaves reproduces the eliminated energy, even up to a nonzero
integer scale (hence none with rational weights).  Singletons give `4m = 2C`, cuts `6m = 2C`. -/
theorem eliminated_not_pairwise (m : Int) (hm : m ≠ 0) (wab wac wad wbc wbd wcd : Int) :
    ¬ ∀ a b c d, m * eff a b c d =
      wab * dist a b + wac * dist a c + wad * dist a d +
        wbc * dist b c + wbd * dist b d + wcd * dist c d := by
  intro h
  have s1 := h 1 0 0 0
  have s2 := h 0 1 0 0
  have s3 := h 0 0 1 0
  have s4 := h 0 0 0 1
  have c1 := h 1 1 0 0
  have c2 := h 1 0 1 0
  have c3 := h 1 0 0 1
  simp only [
    show eff 1 0 0 0 = 1 by decide,
    show eff 0 1 0 0 = 1 by decide,
    show eff 0 0 1 0 = 1 by decide,
    show eff 0 0 0 1 = 1 by decide,
    show eff 1 1 0 0 = 2 by decide,
    show eff 1 0 1 0 = 2 by decide,
    show eff 1 0 0 1 = 2 by decide,
    show dist 0 0 = 0 by decide,
    show dist 0 1 = 1 by decide,
    show dist 1 0 = 1 by decide,
    show dist 1 1 = 0 by decide,
    Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at s1 s2 s3 s4 c1 c2 c3
  omega

/-! ## Auxiliary binary variables: a quadratic representation of `OR` (C14-064, upper bound) -/

def value : List Bool → Nat
  | [] => 0
  | b :: r => cond b 1 0 + 2 * value r

def digits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, t => decide (t % 2 = 1) :: digits k (t / 2)

theorem digits_length (k t : Nat) : (digits k t).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [digits, ih]

theorem value_digits (k t : Nat) (h : t < 2 ^ k) : value (digits k t) = t := by
  induction k generalizing t with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    simp only [digits, value]
    rw [ih (t / 2) (by rw [Nat.pow_succ] at h; omega)]
    by_cases e : t % 2 = 1 <;> simp [e] <;> omega

/-- The quadratic in `s = Σ xᵢ` and `t = Σ 2ⁱ yᵢ`. -/
def Q (s t : Nat) : Int := 1 - (((s : Int) - 2 * t - 1) * ((s : Int) - 2 * t - 2)) / 2

theorem consecutive_nonneg (u : Int) : 0 ≤ u * (u - 1) := by
  by_cases h : u ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

/-- `max_y Q = OR(x)` with `k` auxiliary bits whenever `n ≤ 2^(k+1)`. -/
theorem or_quadratic (k : Nat) (x : List Bool) (h : x.length ≤ 2 ^ (k + 1)) :
    let s := x.countP id
    (∀ y : List Bool, y.length = k → Q s (value y) ≤ if s = 0 then 0 else 1) ∧
      ∃ y : List Bool, y.length = k ∧ Q s (value y) = if s = 0 then 0 else 1 := by
  intro s
  have hs : s ≤ 2 ^ (k + 1) := Nat.le_trans List.countP_le_length h
  have shape : ∀ t : Nat, Q s t = 1 -
      (((s : Int) - 2 * t - 1) * (((s : Int) - 2 * t - 1) - 1)) / 2 := by
    intro t; unfold Q
    rw [show (s : Int) - 2 * t - 2 = (s : Int) - 2 * t - 1 - 1 by omega]
  constructor
  · intro y _
    rw [shape]
    have nn := consecutive_nonneg ((s : Int) - 2 * value y - 1)
    split
    · rename_i h0
      have : (1 : Int) * 2 ≤
          (-((s : Int) - 2 * value y - 1)) * (-(((s : Int) - 2 * value y - 1) - 1)) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at this
      omega
    · omega
  · by_cases h0 : s = 0
    · refine ⟨digits k 0, digits_length k 0, ?_⟩
      rw [value_digits k 0 (Nat.pow_pos (by omega)), ite_eq_left h0, h0]
      rfl
    · refine ⟨digits k ((s - 1) / 2), digits_length _ _, ?_⟩
      have ht : (s - 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hs; omega
      rw [value_digits k _ ht, ite_eq_right h0, shape]
      have : (s : Int) - 2 * ((s - 1) / 2 : Nat) - 1 = 0 ∨
          (s : Int) - 2 * ((s - 1) / 2 : Nat) - 1 = 1 := by omega
      rcases this with e | e <;> rw [e] <;> rfl

end Recovered.Representation

#print axioms Recovered.Representation.Iso.ext
#print axioms Recovered.Representation.invariant_verdict_constant
#print axioms Recovered.Representation.two_alignments_same_verdict
#print axioms Recovered.Representation.simultaneous_relabeling_counterexample
#print axioms Recovered.Representation.invariant_iff_orbit_function
#print axioms Recovered.Representation.nonconstant_invariant_iff
#print axioms Recovered.Representation.same_mark_invariant
#print axioms Recovered.Representation.nontrivial_orbit_only_constants
#print axioms Recovered.Representation.swap_swap
#print axioms Recovered.Representation.all_permutations_constant
#print axioms Recovered.Representation.all_bridges_collapse
#print axioms Recovered.Representation.all_bridges_injective_counterexample
#print axioms Recovered.Representation.star_eliminated
#print axioms Recovered.Representation.eliminated_not_pairwise
#print axioms Recovered.Representation.digits_length
#print axioms Recovered.Representation.value_digits
#print axioms Recovered.Representation.consecutive_nonneg
#print axioms Recovered.Representation.or_quadratic
