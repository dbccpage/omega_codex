import Init

/-!
# 004 — Computation and implementation

Recovered from `foundations_v4.md` (Foundations IV): FL192 (trace agreement
is not implementation), FL209 (deterministic implementation transport),
FL212 (hidden dynamics), FL199 (reversible learning theorem).

Status: PROVED.  All witnesses are finite and explicit.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-- Iterate (head-first). -/
def iterAt {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterAt f n x)

theorem iterAt_fixpoint {α : Type} (f : α → α) (a : α) (h : f a = a)
    (n : Nat) : iterAt f n a = a := by
  induction n with
  | zero => rfl
  | succ n ih => show f (iterAt f n a) = a; rw [ih, h]

/-! ## FL192 — trace agreement is not implementation -/

def f192 : Nat → Nat := fun v => match v with
  | 0 => 1 | 1 => 1 | _ => 2

def g192 : Nat → Nat := fun v => match v with
  | 0 => 1 | 1 => 1 | _ => 0

theorem orbit01 (f : Nat → Nat) (h0 : f 0 = 1) (h1 : f 1 = 1)
    (n : Nat) : iterAt f n 0 = 0 ∨ iterAt f n 0 = 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    show f (iterAt f n 0) = 0 ∨ f (iterAt f n 0) = 1
    rcases ih with h | h
    · rw [h, h0]; exact Or.inr rfl
    · rw [h, h1]; exact Or.inr rfl

theorem f192_g192_agree_on_trace (n : Nat) :
    iterAt f192 n 0 = iterAt g192 n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f192 (iterAt f192 n 0) = g192 (iterAt g192 n 0)
    have hf := orbit01 f192 (by decide) (by decide) n
    have hg := orbit01 g192 (by decide) (by decide) n
    rcases hf with hf | hf <;> rcases hg with hg | hg <;>
      rw [hf, hg] <;> rfl

/-- **FL192**: identical traces from the initial state do not make two
transition functions equal — `f` and `g` agree on the whole orbit of `0`
yet differ at state `2`. -/
theorem fl192_trace_not_implementation :
    (∀ n, iterAt f192 n 0 = iterAt g192 n 0) ∧ f192 2 ≠ g192 2 :=
  ⟨f192_g192_agree_on_trace, by decide⟩

/-! ## FL209 — deterministic implementation transport -/

/-- **FL209**: a section `e` with commuting square `α ∘ R = T ∘ α`
transports iterates. -/
theorem fl209_transport {A P : Type} (α : A → P) (e : P → A)
    (R : A → A) (T : P → P)
    (hsec : ∀ x, α (e x) = x)
    (hcomm : ∀ a, α (R a) = T (α a)) (x : P) (n : Nat) :
    α (iterAt R n (e x)) = iterAt T n x := by
  induction n generalizing x with
  | zero => exact hsec x
  | succ n ih =>
    show α (R (iterAt R n (e x))) = T (iterAt T n x)
    rw [hcomm, ih]

/-! ## FL212 — hidden dynamics -/

/-- **FL212**: under a constant readout the identity and flip dynamics are
observationally identical forever, while the dynamics differ — complete
preparation plus observation cannot identify hidden dynamics. -/
theorem fl212_hidden_dynamics :
    (∀ O : Bool → Bool, (∀ b, O b = O false) →
      ∀ n, O (iterAt id n false) = O (iterAt (fun b => !b) n false)) ∧
    id ≠ (fun b => !b) := by
  refine ⟨fun O hO n => by
    rw [hO (iterAt id n false), hO (iterAt (fun b => !b) n false)], ?_⟩
  intro h
  exact Bool.noConfusion (congrFun h false)

/-! ## FL199 — reversible learning -/

/-- The reversible learning step on `𝔽₂⁴` (FL199). -/
def Lrev (e s x y : Bool) : Bool × Bool × Bool × Bool :=
  (e, s ^^ e, x, y ^^ ((s ^^ e) && x))

/-- Its inverse (same shape, state slot used before update). -/
def Linv (e s x y : Bool) : Bool × Bool × Bool × Bool :=
  (e, s ^^ e, x, y ^^ (s && x))

theorem Lrev_bijective (e s x y : Bool) :
    Linv (Lrev e s x y).1 (Lrev e s x y).2.1 (Lrev e s x y).2.2.1
        (Lrev e s x y).2.2.2 = (e, s, x, y) ∧
    Lrev (Linv e s x y).1 (Linv e s x y).2.1 (Linv e s x y).2.2.1
        (Linv e s x y).2.2.2 = (e, s, x, y) := by
  constructor <;>
    (cases e <;> cases s <;> cases x <;> cases y <;> decide)

/-- **FL199 (learning step)**: from `(w, false, x, false)` the step stores
`w` into the state slot and outputs the demanded `w && x`, with zero
erasure (bijectivity above). -/
theorem Lrev_learns (w x : Bool) :
    (Lrev w false x false).2.1 = w ∧ (Lrev w false x false).2.2.2 = (w && x) := by
  cases w <;> cases x <;> exact ⟨rfl, rfl⟩

end Anomalon.Recovered

#print axioms Anomalon.Recovered.fl192_trace_not_implementation
#print axioms Anomalon.Recovered.fl209_transport
#print axioms Anomalon.Recovered.fl212_hidden_dynamics
#print axioms Anomalon.Recovered.Lrev_bijective
#print axioms Anomalon.Recovered.Lrev_learns
