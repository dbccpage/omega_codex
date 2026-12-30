/- Run with the repository's pinned Lean. Only the implicit Init import is used. -/
namespace Apeiron

/-- The parties supply the replay and the report. X can be a history log. -/
structure Terms (X A O : Type) where
  step : X → A → X
  read : X → O

namespace Terms
variable {X A O R T : Type} (m : Terms X A O)

def run (x : X) : List A → X
  | [] => x
  | a :: w => run (m.step x a) w

def Same (x y : X) : Prop :=
  ∀ w, m.read (m.run x w) = m.read (m.run y w)

def Stable (E : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, E x y → ∀ a, E (m.step x a) (m.step y a)

def Exact (E : X → X → Prop) : Prop :=
  (∀ ⦃x y⦄, E x y → m.read x = m.read y) ∧ m.Stable E

theorem exact_same : m.Exact m.Same :=
  ⟨fun _ _ h => h [], fun _ _ h a w => h (a :: w)⟩

/-- Any exact relation refines agreement after all continuations. -/
theorem coarsest {E : X → X → Prop} (h : m.Exact E) {x y} (e : E x y) :
    m.Same x y := by
  intro w
  induction w generalizing x y with
  | nil => exact h.1 e
  | cons a w ih => exact ih (h.2 e a)

def rel : Setoid X where
  r := m.Same
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm,
    fun h k w => (h w).trans (k w)⟩

abbrev Row := Quotient m.rel

def row (x : X) : m.Row := Quotient.mk m.rel x

theorem row_eq {x y} : m.row x = m.row y ↔ m.Same x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := m.rel) h⟩

/-- A proposed readout (or a proposed successor row) descends exactly on these terms. -/
theorem descends (f : X → T) :
    (∃ g : m.Row → T, ∀ x, g (m.row x) = f x) ↔
    ∀ ⦃x y⦄, m.Same x y → f x = f y := by
  constructor
  · rintro ⟨g, hg⟩ x y h
    exact (hg x).symm.trans ((congrArg g (m.row_eq.mpr h)).trans (hg y))
  · intro h
    exact ⟨Quotient.lift f (fun _ _ e => h e), fun _ => rfl⟩

def view : m.Row → O :=
  Quotient.lift m.read (fun _ _ h => m.exact_same.1 h)

def act (a : A) : m.Row → m.Row :=
  Quotient.lift (fun x => m.row (m.step x a))
    (fun _ _ h => m.row_eq.mpr (m.exact_same.2 h a))

theorem replay (x : X) (a : A) :
    m.view (m.row x) = m.read x ∧ m.act a (m.row x) = m.row (m.step x a) :=
  ⟨rfl, rfl⟩

def kernel (record : X → R) : Setoid X where
  r x y := record x = record y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Forgetting an existing record is safe for prediction iff no future is lost.
    Updating that record in place would additionally require stability of its kernel. -/
theorem factors (record : X → R) :
    (∃ g : Quotient (kernel record) → m.Row,
      ∀ x, g (Quotient.mk _ x) = m.row x) ↔
    ∀ ⦃x y⦄, record x = record y → m.Same x y := by
  constructor
  · rintro ⟨g, hg⟩ x y h
    apply m.row_eq.mp
    exact (hg x).symm.trans ((congrArg g (Quotient.sound h)).trans (hg y))
  · intro h
    exact ⟨Quotient.lift m.row (fun _ _ e => m.row_eq.mpr (h e)), fun _ => rfl⟩

/-- Add one operation and one readout. Unit or the identity gives a single change. -/
def extend (b : X → X) (t : X → T) : Terms X (Option A) (O × T) where
  step x a := match a with
    | none => b x
    | some i => m.step x i
  read x := (m.read x, t x)

variable (b : X → X) (t : X → T)

theorem refines {x y} (h : (m.extend b t).Same x y) : m.Same x y := by
  apply m.coarsest (E := (m.extend b t).Same) _ h
  exact ⟨fun _ _ e => congrArg Prod.fst ((m.extend b t).exact_same.1 e),
    fun _ _ e a => (m.extend b t).exact_same.2 e (some a)⟩

/-- Two local tests on the old rows decide preservation for arbitrary mixed words. -/
theorem revision :
    (∀ x y, (m.extend b t).Same x y ↔ m.Same x y) ↔
    (∀ ⦃x y⦄, m.Same x y → t x = t y) ∧
    (∀ ⦃x y⦄, m.Same x y → m.Same (b x) (b y)) := by
  constructor
  · intro h
    have k := (m.extend b t).exact_same
    exact ⟨fun x y e => congrArg Prod.snd (k.1 ((h x y).mpr e)),
      fun x y e => m.refines b t (k.2 ((h x y).mpr e) none)⟩
  · rintro ⟨ht, hb⟩ x y
    refine ⟨m.refines b t, fun e => (m.extend b t).coarsest (E := m.Same) ?_ e⟩
    refine ⟨fun _ _ h => Prod.ext (m.exact_same.1 h) (ht h), ?_⟩
    intro u v h a
    cases a with
    | none => exact hb h
    | some i => exact m.exact_same.2 h i

/- The letters are shared experimental instructions. Each side may implement
    a letter by a different native word, on a different raw carrier. -/
variable {Y : Type} (n : Terms Y A O)

def Match (x : X) (y : Y) : Prop :=
  ∀ w, m.read (m.run x w) = n.read (n.run y w)

/-- A proposed pair of new readings and actions preserves *every old match*
    exactly when both agree locally. The quantifier includes hidden variants. -/
theorem bilingual (c : Y → Y) (u : Y → T) :
    (∀ x y, m.Match n x y → (m.extend b t).Match (n.extend c u) x y) ↔
    (∀ ⦃x y⦄, m.Match n x y → t x = u y) ∧
    (∀ ⦃x y⦄, m.Match n x y → m.Match n (b x) (c y)) := by
  constructor
  · intro h
    refine ⟨fun x y e => congrArg Prod.snd (h x y e []), ?_⟩
    intro x y e w
    have old : ∀ z v, (m.extend b t).Match (n.extend c u) z v → m.Match n z v := by
      intro z v k l
      induction l generalizing z v with
      | nil => exact congrArg Prod.fst (k [])
      | cons a l ih => exact ih (m.step z a) (n.step v a) (fun s => k (some a :: s))
    exact old (b x) (c y) (fun s => h x y e (none :: s)) w
  · rintro ⟨ht, hb⟩ x y e w
    induction w generalizing x y with
    | nil => exact Prod.ext (e []) (ht e)
    | cons a w ih =>
      cases a with
      | none => exact ih _ _ (hb e)
      | some i => exact ih (m.step x i) (n.step y i) (fun s => e (i :: s))

end Terms

namespace Words
variable {A O : Type} (f : List A → O)

def logTerms : Terms (List A) A O where
  step h a := h ++ [a]
  read := f

theorem append_run (h w : List A) :
    (logTerms f).run h w = h ++ w := by
  induction w generalizing h with
  | nil => exact (List.append_nil h).symm
  | cons a w ih =>
    change (logTerms f).run (h ++ [a]) w = _
    rw [ih, List.append_assoc]
    rfl

/-- When can histories themselves be multiplied as rows? -/
theorem product_iff :
    (∃ mul : (logTerms f).Row → (logTerms f).Row → (logTerms f).Row,
      ∀ h k, mul ((logTerms f).row h) ((logTerms f).row k) =
        (logTerms f).row (h ++ k)) ↔
    ∀ p x y, (logTerms f).Same x y → (logTerms f).Same (p ++ x) (p ++ y) := by
  let m := logTerms f
  constructor
  · rintro ⟨mul, hm⟩ p x y h
    apply m.row_eq.mp
    rw [← hm, ← hm, m.row_eq.mpr h]
  · intro left
    have right (x y : List A) (h : m.Same x y) (p : List A) :
        m.Same (x ++ p) (y ++ p) := by
      intro w
      have e := h (p ++ w)
      unfold m at *
      rw [append_run, append_run, List.append_assoc, List.append_assoc]
      rw [append_run, append_run] at e
      exact e
    refine ⟨Quotient.lift₂ (fun x y => m.row (x ++ y)) ?_, fun _ _ => rfl⟩
    intro x y x' y' ex ey
    apply m.row_eq.mpr
    intro w
    exact (right x x' ex y w).trans (left x' y y' ey w)

end Words

namespace Pulse

/-- A strictly weaker input than the six observed bits. -/
def Prefix (f : Nat → Bool) : Prop :=
  f 0 = true ∧ f 1 = false ∧ f 2 = false ∧ f 3 = true

variable {R : Type} {f : Nat → Bool} {r : Nat → R}

structure Tracks (r : Nat → R) (f : Nat → Bool) : Prop where
  read : ∀ ⦃i j⦄, r i = r j → f i = f j
  step : ∀ ⦃i j⦄, r i = r j → r (i+1) = r (j+1)

theorem three (h : Prefix f) (k : Tracks r f) :
    r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  exact ⟨fun e => Bool.noConfusion (h0.symm.trans ((k.read e).trans h1)),
    fun e => Bool.noConfusion (h0.symm.trans ((k.read e).trans h2)),
    fun e => Bool.noConfusion (h2.symm.trans ((k.read (k.step e)).trans h3))⟩

def AtMostThree (r : Nat → R) : Prop :=
  ∀ i j k l, r i = r j ∨ r i = r k ∨ r j = r k ∨ r l = r i ∨ r l = r j ∨ r l = r k

theorem forced (h : Prefix f) (k : Tracks r f) (cap : AtMostThree r) :
    ∀ n, r (n+3) = r n ∧ f (n+3) = f n := by
  obtain ⟨a,b,c⟩ := three h k
  have start : r 3 = r 0 := by
    rcases cap 0 1 2 3 with e|e|e|e|e|e
    · exact (a e).elim
    · exact (b e).elim
    · exact (c e).elim
    · exact e
    · exact Bool.noConfusion (h.2.2.2.symm.trans ((k.read e).trans h.2.1))
    · exact Bool.noConfusion (h.2.2.2.symm.trans ((k.read e).trans h.2.2.1))
  intro n
  induction n with
  | zero => exact ⟨start, k.read start⟩
  | succ n ih => exact ⟨k.step ih.1, k.read (k.step ih.1)⟩

/-- An implementation constructed after the lower bound. -/
inductive Phase where
  | flash | early | late
  deriving DecidableEq
open Phase

def tick : Phase → Phase
  | flash => early
  | early => late
  | late => flash

def lamp : Phase → Bool
  | flash => true
  | _ => false

def orbit (step : Phase → Phase) : Nat → Phase
  | 0 => flash
  | n+1 => step (orbit step n)

def pulse (n : Nat) := lamp (orbit tick n)

theorem attained :
    Prefix pulse ∧ Tracks (orbit tick) pulse ∧ AtMostThree (orbit tick) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ _ h => congrArg lamp h,
    fun _ _ h => congrArg tick h⟩, ?_⟩
  intro i j k l
  generalize orbit tick i = a, orbit tick j = b, orbit tick k = c, orbit tick l = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def foil (n : Nat) := if n < 6 then pulse n else false

theorem finite_ambiguity :
    (∀ n, n < 6 → foil n = pulse n) ∧ foil 6 ≠ pulse 6 :=
  ⟨fun n h => ite_eq_left h, by decide⟩

theorem Tracks.shift (k : Tracks r f) {i j : Nat} (e : r i = r j) (d : Nat) :
    r (i+d) = r (j+d) := by
  induction d with
  | zero => exact e
  | succ _ ih => exact k.step ih

def window (f : Nat → Bool) (d i : Nat) : Fin d → Bool :=
  fun z => f (i + z.val)

/-- The first failure of a fixed window rule forces distinct records through
    the start of the failed window. There is no periodicity hypothesis. -/
theorem first_failure {d k : Nat} (predict : (Fin d → Bool) → Bool)
    (past : ∀ i, i < k → predict (window f d i) = f (i+d))
    (fail : predict (window f d k) ≠ f (k+d)) (tr : Tracks r f)
    {i j : Nat} (lt : i < j) (le : j ≤ k) : r i ≠ r j := by
  intro e
  have shifted := tr.shift e (k-j)
  rw [Nat.add_sub_of_le le] at shifted
  have w : window f d (i+(k-j)) = window f d k :=
    funext fun z => tr.read (tr.shift shifted z.val)
  apply fail
  rw [← w, past _ (by omega)]
  exact tr.read (tr.shift shifted d)

def nextBit (w : Fin 2 → Bool) : Bool := !(w 0 || w 1)

theorem pulse_law (n : Nat) : nextBit (window pulse 2 n) = pulse (n+2) := by
  change (!(lamp (orbit tick n) || lamp (tick (orbit tick n)))) =
    lamp (tick (tick (orbit tick n)))
  cases orbit tick n <;> rfl

/-- Dissent from the pulse at index k+2 needs at least k+1 records. -/
theorem dissent {k : Nat} (h : ∀ n, n < k+2 → f n = pulse n)
    (miss : f (k+2) ≠ pulse (k+2)) (tr : Tracks r f)
    {i j : Nat} (lt : i < j) (le : j ≤ k) : r i ≠ r j := by
  have w (n : Nat) (hn : n ≤ k) : window f 2 n = window pulse 2 n :=
    funext fun z => h _ (by omega)
  apply first_failure nextBit _ _ tr lt le
  · intro n hn
    rw [w n (by omega), h _ (by omega), pulse_law]
  · rw [w k (Nat.le_refl _), pulse_law]
    exact Ne.symm miss

/-- Sharp whenever the first missed output is a flash. Freeze at its first
    preceding dark position, so the last record repeats indefinitely. -/
theorem freeze (k : Nat) (flash_due : pulse (k+2) = true) :
    let r := fun n => min n k
    let g := fun n => pulse (r n)
    Tracks r g ∧ (∀ n, r n ≤ k) ∧ (∀ n, n < k+2 → g n = pulse n) ∧
      g (k+2) = false := by
  have dark : pulse k = false ∧ pulse (k+1) = false := by
    rw [← pulse_law] at flash_due
    change (!(pulse k || pulse (k+1))) = true at flash_due
    cases e : pulse k <;> cases d : pulse (k+1) <;> simp_all
  dsimp only
  refine ⟨⟨fun _ _ h => congrArg pulse h, ?_⟩, fun n => Nat.min_le_right n k, ?_, ?_⟩
  · intro i j e
    change min i k = min j k at e
    change min (i+1) k = min (j+1) k
    omega
  · intro n hn
    by_cases hn' : n ≤ k
    · rw [Nat.min_eq_left hn']
    · have : n = k+1 := by omega
      rw [this, Nat.min_eq_right (by omega), dark.1, dark.2]
  · rw [Nat.min_eq_right (by omega), dark.1]

theorem five (h : ∀ n, n < 6 → f n = pulse n) (miss : f 6 = false)
    (tr : Tracks r f) {i j : Nat} (lt : i < j) (le : j ≤ 4) : r i ≠ r j :=
  dissent (k := 4) h (by change f 6 ≠ true; rw [miss]; decide) tr lt le

/-- Native operations of the second language. Words execute left to right. -/
def p : Phase → Phase
  | flash => early
  | early => flash
  | late => late

def q : Phase → Phase
  | flash => flash
  | early => late
  | late => early

def pq (x : Phase) := q (p x)
def qp (x : Phase) := p (q x)

theorem alignment :
    ∀ x, pq (q x) = q (tick x) ∧ qp x = tick x ∧ lamp (q x) = lamp x := by
  intro x
  cases x <;> decide

theorem translations (n : Nat) :
    lamp (orbit pq n) = pulse n ∧ lamp (orbit qp n) = pulse n := by
  have e : orbit pq n = q (orbit tick n) ∧ orbit qp n = orbit tick n := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      exact ⟨(congrArg pq ih.1).trans (alignment _).1,
        (congrArg qp ih.2).trans (alignment _).2.1⟩
  exact ⟨(congrArg lamp e.1).trans (alignment _).2.2, congrArg lamp e.2⟩

theorem separator :
    lamp (p (orbit pq 1)) ≠ lamp (p (orbit qp 1)) := by decide

theorem no_shorter :
    lamp (orbit id 1) ≠ pulse 1 ∧ lamp (orbit p 2) ≠ pulse 2 ∧
    lamp (orbit q 1) ≠ pulse 1 ∧ lamp (orbit (p ∘ p) 1) ≠ pulse 1 ∧
    lamp (orbit (q ∘ q) 1) ≠ pulse 1 := by decide

end Pulse
end Apeiron
#print axioms Apeiron.Terms.exact_same
#print axioms Apeiron.Terms.coarsest
#print axioms Apeiron.Terms.row_eq
#print axioms Apeiron.Terms.descends
#print axioms Apeiron.Terms.replay
#print axioms Apeiron.Terms.factors
#print axioms Apeiron.Terms.refines
#print axioms Apeiron.Terms.revision
#print axioms Apeiron.Terms.bilingual
#print axioms Apeiron.Words.append_run
#print axioms Apeiron.Words.product_iff
#print axioms Apeiron.Pulse.three
#print axioms Apeiron.Pulse.forced
#print axioms Apeiron.Pulse.attained
#print axioms Apeiron.Pulse.finite_ambiguity
#print axioms Apeiron.Pulse.alignment
#print axioms Apeiron.Pulse.translations
#print axioms Apeiron.Pulse.separator
#print axioms Apeiron.Pulse.no_shorter
#print axioms Apeiron.Pulse.Tracks.shift
#print axioms Apeiron.Pulse.first_failure
#print axioms Apeiron.Pulse.five
#print axioms Apeiron.Pulse.pulse_law
#print axioms Apeiron.Pulse.dissent
#print axioms Apeiron.Pulse.freeze
