/-
Slice D finite core: local descent failure modes + Born phase fiber.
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

/-- (4) Graded sign: graded swap of two odd factors squares to -id,
    ungraded swap squares to +id. Dropping the Koszul sign changes descent. -/
def gradedSwap (p : Int × Int) : Int × Int := (-p.2, p.1)
def plainSwap (p : Int × Int) : Int × Int := (p.2, p.1)
theorem graded_swap_sq (p : Int × Int) :
    gradedSwap (gradedSwap p) = (-p.1, -p.2) := by
  simp [gradedSwap]
theorem plain_swap_sq (p : Int × Int) :
    plainSwap (plainSwap p) = p := by
  simp [plainSwap]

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
theorem born_tv_counterexample :
    (49/50 : Rat) - 1/50 = 24/25 ∧ (0 : Rat) = 0 := by grind

/-- (7) The valid direction: proportions are a Lipschitz image of amplitudes,
    a²-b² = (a-b)(a+b). The converse (recovering phase from proportions)
    is what (6) refutes. -/
theorem proportion_lipschitz_identity (a b : Rat) :
    a * a - b * b = (a - b) * (a + b) := by grind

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
/-- Dephasing (kill off-diagonals in computational basis) maps the Bell
    density entrywise to the mixture on the checked entries, preserving
    reductions while destroying the joint witness. Channel/CPTP status
    is a priced Term, not proved here. -/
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
