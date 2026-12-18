/-
Slice D finite core: local descent failure modes + Born phase fiber.
PR1512 repair (Slice A): Koszul graded swap corrected (tau^2 = id; the
former (-y,x) map is the rotation/complex structure J, J^2 = -id, not tau);
Born fiber-preservation criterion added (monomial positive, Hadamard
negative).  Static fixed-basis Born proportions (QM-020) are unchanged.
Lean 4 core only (no Mathlib), exact Int/Rat, no sorry/axiom/admit.
holds_on: the explicit finite carriers below.
Does NOT establish: AQFT net axioms in continuum, Born rule derivation,
Gleason, Tsirelson bound over C, MUB(6), or any GR statement.
AuthorityEffect: None.
-/

/-- (1) Pairwise-compatible windows, no global section (triangle parity).
    Windows demand x=y, y=z, x≠z. Local sections exist pairwise. -/
theorem triangle_no_global : ¬ ∃ x y z : Bool, x = y ∧ y = z ∧ x ≠ z := by
  rintro ⟨x, y, z, h1, h2, h3⟩
  exact h3 (h1.trans h2)

/-- (2) Sign cocycle: transitions +1,+1,-1 around a triangle admit no
    trivialisation by local signs s0,s1,s2 ∈ {±1} (product obstruction). -/
theorem sign_cocycle_no_trivialisation (s0 s1 s2 : Int)
    (h0 : s0 * s0 = 1) (h1 : s1 = s0) (h2 : s2 = s1) (h3 : s0 = -s2) :
    False := by
  have : s0 = -s0 := by omega
  have hs0 : s0 = 0 := by omega
  rw [hs0] at h0
  simp at h0

/-- (3) Noncommuting restrictions: order of two local restrictions matters.
    f flips first bit, g copies first bit into second. -/
def restrF (p : Bool × Bool) : Bool × Bool := (!p.1, p.2)
def restrG (p : Bool × Bool) : Bool × Bool := (p.1, p.1)
theorem restrictions_noncommute :
    restrF (restrG (false, false)) ≠ restrG (restrF (false, false)) := by
  decide

/-- (4) Graded (Koszul) swap.  For homogeneous tensor factors of parities
    `p, q`, `tau (v ⊗ w) = (-1)^(p*q) (w ⊗ v)`.  Hence `tau^2 = id`
    ALWAYS, including odd-odd: the sign is paid twice.  The genuine
    Koszul discrepancy is relative to the plain swap: on odd-odd factors
    `tau = - plainSwap`, so dropping the sign flips the exchanged term
    (graded commutativity / fermionic descent), even though both square
    to `+id`.  A homogeneous tensor is encoded `(coeff, parity₁, parity₂)`.
    The map `J (x, y) = (-y, x)` formerly staged here is NOT `tau`: it is
    the rotation / complex structure on one space, and `J^2 = -id` is a
    fact about `J`, not about the graded swap. -/
def koszulSign (p q : Bool) : Int := if p && q then -1 else 1
def gradedSwap (t : Int × Bool × Bool) : Int × Bool × Bool :=
  (koszulSign t.2.1 t.2.2 * t.1, t.2.2, t.2.1)
def plainSwap (t : Int × Bool × Bool) : Int × Bool × Bool :=
  (t.1, t.2.2, t.2.1)
theorem graded_swap_sq (t : Int × Bool × Bool) :
    gradedSwap (gradedSwap t) = t := by
  obtain ⟨a, p, q⟩ := t
  cases p <;> cases q <;> simp [gradedSwap, koszulSign]
theorem plain_swap_sq (t : Int × Bool × Bool) :
    plainSwap (plainSwap t) = t := by
  obtain ⟨a, p, q⟩ := t
  simp [plainSwap]
/-- Odd-odd: `tau` is minus the plain swap (the Koszul discrepancy). -/
theorem graded_swap_odd_odd (a : Int) :
    gradedSwap (a, true, true) = (-a, true, true) ∧
    plainSwap (a, true, true) = (a, true, true) := by
  simp [gradedSwap, plainSwap, koszulSign]
theorem graded_swap_odd_odd_ne_plain {a : Int} (ha : a ≠ 0) :
    gradedSwap (a, true, true) ≠ plainSwap (a, true, true) := by
  simp [gradedSwap, plainSwap, koszulSign]
  omega
/-- If at least one factor is even, `tau` agrees with the plain swap. -/
theorem graded_swap_even (a : Int) (p q : Bool) (h : ¬ (p && q)) :
    gradedSwap (a, p, q) = plainSwap (a, p, q) := by
  simp [gradedSwap, plainSwap, koszulSign, h]
/-- The former staged map, correctly named: rotation `J`, `J^2 = -id`.
    This does not contradict `graded_swap_sq`; `J` does not swap tensor
    factors and carries no parity data. -/
def rotationJ (p : Int × Int) : Int × Int := (-p.2, p.1)
theorem rotationJ_sq (p : Int × Int) :
    rotationJ (rotationJ p) = (-p.1, -p.2) := by
  simp [rotationJ]

/-- (5) CHSH deterministic bound: ±1 assignments (Bool-encoded) give |S| ≤ 2.
    This is the classical joint-extension ceiling; it does not prove any
    quantum value. -/
def sgn (b : Bool) : Int := if b then 1 else -1
theorem chsh_deterministic_bound (a0 a1 b0 b1 : Bool) :
    -2 ≤ sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0
      - sgn a1 * sgn b1 ∧
    sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0
      - sgn a1 * sgn b1 ≤ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-- (6) Born phase fiber, exact Gaussian-rational amplitudes as pairs.
    normSq (a,b) = a²+b². Amplitudes (3/5,0),(±4/5,0) have identical
    proportions (9/25,16/25); after mixing M(u,v)=(u+v,u-v) the
    normalised proportions are (49/50,1/50) vs (1/50,49/50):
    total variation 24/25 from zero pre-mixing variation. Hence no finite
    Lipschitz constant bounds post-mixing proportion TV by pre-mixing TV. -/
def normSq (p : Rat × Rat) : Rat := p.1 * p.1 + p.2 * p.2
theorem born_proportions_collide :
    normSq (3/5, 0) = 9/25 ∧ normSq (4/5, 0) = 16/25 ∧
    normSq (-4/5, 0) = 16/25 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold normSq <;> grind
theorem born_mixed_separate :
    normSq (3/5 + 4/5, 0) = 49/25 ∧ normSq (3/5 - 4/5, 0) = 1/25 ∧
    normSq (3/5 + -4/5, 0) = 1/25 ∧ normSq (3/5 - -4/5, 0) = 49/25 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold normSq <;> grind
/-- Total variation of two 2-outcome proportion vectors. -/
def ratAbs (x : Rat) : Rat := if x < 0 then -x else x
def tv2 (p q : Rat × Rat) : Rat :=
  (ratAbs (p.1 - q.1) + ratAbs (p.2 - q.2)) / 2
/-- Hadamard mixing (unnormalised `(a+b, a-b)`; the unitary Hadamard
    gives the same normalised proportions) does NOT preserve the Born
    fiber: pre-mixing TV is `0`, post-mixing TV is `24/25`. -/
theorem born_tv_counterexample :
    tv2 (9/25, 16/25) (9/25, 16/25) = 0 ∧
    tv2 (49/50, 1/50) (1/50, 49/50) = 24/25 := by
  unfold tv2 ratAbs; grind

/-- (7) The valid direction: proportions are a Lipschitz image of amplitudes,
    a²-b² = (a-b)(a+b). The converse (recovering phase from proportions)
    is what (6) refutes. -/
theorem proportion_lipschitz_identity (a b : Rat) :
    a * a - b * b = (a - b) * (a + b) := by grind

/-- (7b) Born fiber-preservation criterion, positive side.  Weights are
    the unnormalised Born proportions `(‖c₁‖², ‖c₂‖²)`; normalisation is
    a common positive factor and does not affect preservation.
    Identity and diagonal phases preserve weights exactly; a permutation
    permutes them (so TV is preserved); hence every monomial map
    (permutation ∘ diagonal phase) maps Born fibers to Born fibers.
    The general complex criterion — a unitary preserves every Born
    fiber iff it is monomial — is proved in the report (cross terms
    `U_ij conj(U_ik) c_j conj(c_k)` must vanish); Lean here proves the
    positive classes exactly and the finite row-necessity witness and
    Hadamard counterexample below.  Static fixed-basis proportions
    (QM-020) are intact: nothing here refutes the static statement;
    preservation fails only under non-monomial mixing/dynamics. -/
def weights (c₁ c₂ : Rat × Rat) : Rat × Rat := (normSq c₁, normSq c₂)
def phaseMul (u z : Rat × Rat) : Rat × Rat :=
  (u.1 * z.1 - u.2 * z.2, u.1 * z.2 + u.2 * z.1)
theorem born_identity_preserves (c₁ c₂ : Rat × Rat) :
    weights c₁ c₂ = weights c₁ c₂ := rfl
theorem born_diagonal_phase_preserves (u₁ u₂ c₁ c₂ : Rat × Rat)
    (h₁ : normSq u₁ = 1) (h₂ : normSq u₂ = 1) :
    weights (phaseMul u₁ c₁) (phaseMul u₂ c₂) = weights c₁ c₂ := by
  unfold weights normSq phaseMul at *
  grind
theorem born_permutation_preserves (c₁ c₂ : Rat × Rat) :
    weights c₂ c₁ = ((weights c₁ c₂).2, (weights c₁ c₂).1) := rfl
theorem born_monomial_preserves (u₁ u₂ c₁ c₂ : Rat × Rat)
    (h₁ : normSq u₁ = 1) (h₂ : normSq u₂ = 1) :
    weights (phaseMul u₂ c₂) (phaseMul u₁ c₁)
      = ((weights c₁ c₂).2, (weights c₁ c₂).1) := by
  have h := born_diagonal_phase_preserves u₂ u₁ c₂ c₁ h₂ h₁
  unfold weights at h ⊢
  rw [h]
/-- Row necessity, finite real witness: a mixing row `(a, b)` with both
    entries nonzero does not preserve the fiber — `(1, 1)` and `(1, -1)`
    have the same weights but squared outputs `(a+b)² ≠ (a-b)²`
    (difference `4ab ≠ 0`).  Hadamard is the case `a = b = 1`. -/
theorem born_row_two_nonzero_separates (a b : Rat) (h : a * b ≠ 0) :
    (a + b) * (a + b) ≠ (a - b) * (a - b) := by
  intro heq
  apply h
  grind

/-- (8) Partial trace does not determine the global state.
    Bell density (corners 1/2) and classically correlated mixture
    (diagonal 1/2,0,0,1/2) have the same one-party reduction I/2,
    yet differ globally (off-diagonal 1/2 vs 0). Local data, even on
    both sides, has no unique joint witness. -/
def bellDensity (i j : Nat) : Rat :=
  if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 3)
  then 1/2 else 0
def mixDensity (i j : Nat) : Rat :=
  if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1/2 else 0
/-- Partial trace over second qubit: (Tr_B ρ)_{i,j} = ρ_{2i,2j}+ρ_{2i+1,2j+1}. -/
def ptraceB (ρ : Nat → Nat → Rat) (i j : Nat) : Rat :=
  ρ (2*i) (2*j) + ρ (2*i+1) (2*j+1)
theorem bell_reduction_is_half_identity :
    ptraceB bellDensity 0 0 = 1/2 ∧ ptraceB bellDensity 0 1 = 0 ∧
    ptraceB bellDensity 1 0 = 0 ∧ ptraceB bellDensity 1 1 = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ptraceB bellDensity <;> grind
theorem mix_reduction_is_half_identity :
    ptraceB mixDensity 0 0 = 1/2 ∧ ptraceB mixDensity 0 1 = 0 ∧
    ptraceB mixDensity 1 0 = 0 ∧ ptraceB mixDensity 1 1 = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ptraceB mixDensity <;> grind
theorem global_states_differ : bellDensity 0 3 ≠ mixDensity 0 3 := by
  unfold bellDensity mixDensity; grind
/-- Dephasing witness at the distinguishing entry only: Bell density
    has off-diagonal 1/2 where the mixture has 0. Entrywise equality of
    dephased Bell with the mixture and CPTP/channel status are priced
    Terms / Python checks, not proved by this entry theorem. -/
theorem dephasing_kills_joint_witness :
    bellDensity 0 3 = 1/2 ∧ mixDensity 0 3 = 0 := by
  unfold bellDensity mixDensity; grind

/-- (9) MUB in d=2, unnormalised integer/Gaussian vectors.
    Bases: computational (1,0),(0,1); Hadamard (1,1),(1,-1);
    phase (1,i),(1,-i) as Gaussian pairs. Cross overlaps squared = 1
    with norms 1 and 2, i.e. |⟨u,v⟩|²/(‖u‖²‖v‖²) = 1/2 = 1/d. -/
theorem mub_d2_hadamard_orthogonal :
    (1 : Int) * 1 + 1 * (-1) = 0 ∧ (1 : Int) * 1 + 1 * 1 = 2 := by decide
theorem mub_d2_cross_overlap :
    normSq (1, 0) = 1 ∧ normSq (1, 1) = 2 := by
  refine ⟨?_, ?_⟩ <;> unfold normSq <;> grind
/-- Hadamard H4 first two rows orthogonal (seed for d=4, not d=6). -/
theorem hadamard4_rows_orthogonal :
    (1 : Int)*1 + 1*(-1) + 1*1 + 1*(-1) = 0 := by decide

#print axioms graded_swap_sq
#print axioms graded_swap_odd_odd_ne_plain
#print axioms born_tv_counterexample
#print axioms born_diagonal_phase_preserves
#print axioms born_monomial_preserves
#print axioms born_row_two_nonzero_separates
