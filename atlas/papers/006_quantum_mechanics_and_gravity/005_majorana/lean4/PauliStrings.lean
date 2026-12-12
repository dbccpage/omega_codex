/-!
# Pauli strings over Bool: phase, x and z, with the product rule and the basis action

Source: the carrier is the one named in the lean notes of the TFQM + PFP integration map for
the Jordan-Wigner slice: Pauli strings as (phase in Fin 4, x and z over Bool) with a product
rule, built once and reused by the stabilizer, contextuality and Weyl-Heisenberg slices. The
legacy code it replaces works with dense matrices: PFP (proposal_fidelity_protocol_pfp) at
revision `8050c66900899771766f33e8f5fdd200b7dd9120`, `code/rust/core_lie_theory/src/clifford.rs`
(`pauli_word`, `jordan_wigner_operator`) and TFQM at revision
`127b1519ded2786543d727ecb666dcdf079c1795`, `code/rust/src/lie_theory/clifford.rs`. This module
is a Lean 4.33 core-only construction, not a copy; it has no imports.

Layer: formal distinction. A string is a finite datum; its reading as an operator is fixed by
`act` (the action on computational basis states), and every law below is stated for the datum
and, through `act_mul`, for the operator. It is not a physical claim, not a Hilbert-space
construction and not a performed measurement.

Content. A string `⟨p, x, z⟩` denotes the operator `i^p · ⊗_k X^(x_k) Z^(z_k)` on `n` qubits,
with `n` the common length of `x` and `z` and site 0 the head of the list. Under that reading
`Y = i X Z`, so `Y` is `⟨1, [true], [true]⟩`. The F2 tools are `xorL` (sitewise xor) and `dot`
(F2 inner product). The product `mul` adds the phases and the extra `2 · (z_a · x_b)`, which is
the sign of moving `Z^(z_a)` past `X^(x_b)`. `symp` is the symplectic form
`z_a · x_b + x_a · z_b`; `adj` is the adjoint, `ident n` the identity, `neg` the negative.

Laws, for every length (no size bound):
* `act_mul`: on a basis state `(phase, c)` of the common length, `act (mul a b) = act a ∘ act b`;
  so `mul` is the matrix product of the signed monomial matrices that `act` defines, whose
  entries are `0, ±1, ±i`. `act_smul` and `act_neg`: `i^k a` and `-a` act as `a` followed by
  the scalar `i^k` and `-1`, so `neg` is the negative matrix.
* `act_faithful`: two strings of length `n` with the same action on every basis state of
  length `n` are equal; so equal operators have equal strings.
* `mul_swap`: `b a = a b` when `symp a b = false` and `b a = - a b` when it is true
  (`commute_of_symp_false`, `anticommute_of_symp_true`, `anticommute_ne`).
* `mul_assoc`, `mul_ident_left`, `mul_ident_right`; `mul_self`: `a a = ident n` exactly when
  `a` is Hermitian (`herm`), and `adj_eq_self_iff`: `adj a = a` iff `herm a`.
* `symp_mul_right`, `symp_mul_left`: the symplectic form is additive in each argument, so a
  string commutes with a product of two strings it both anticommutes with.
* `ofWord`: builds a string from a word over `I, X, Y, Z`.
Decided fixtures: `y_eq_i_x_z`, `single_qubit_table`, `single_qubit_hermitian`, `y_matrix`, and
`carrier_fixtures` (pinned values of `mul`, `act`, `adj`, `herm` and `symp` on two-site strings).

Admissions: `S0_lean_core_host`; the chosen carrier (lists of `Bool`, phases in `Fin 4` read as
powers of `i`); the reading `Y = i X Z` with `Z = diag(1, -1)` and basis bit `true` read as the
second basis vector; `DecidableEq` on the carrier.

Restated: the legacy builds dense `GaussianRat` matrices by Kronecker products; here a string is
kept symbolic and the dense matrix is recovered by `act`. Lists of different lengths are allowed
by the definitions (the operations truncate to the shorter list); every law that needs it takes
explicit length hypotheses.

Left out: linear combinations of strings, traces, and the Clifford group action; they belong to
the slices that need them. No minimum or bound is claimed.
-/

namespace WitnessedDifference.PauliStrings

/-! ## F2 vectors as lists of `Bool` -/

/-- Sitewise xor; the result has the length of the shorter list. -/
def xorL : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a ^^ b) :: xorL as bs
  | _, _ => []

/-- F2 inner product: the xor of the sitewise conjunctions. -/
def dot : List Bool → List Bool → Bool
  | a :: as, b :: bs => (a && b) ^^ dot as bs
  | _, _ => false

/-- Parity of the number of `true` entries. -/
def par : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ par bs

theorem xorL_comm : ∀ u v : List Bool, xorL u v = xorL v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [xorL, xorL_comm as bs, Bool.xor_comm a b]

theorem xorL_assoc : ∀ u v w : List Bool, xorL (xorL u v) w = xorL u (xorL v w)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: cs => by
      simp only [xorL, xorL_assoc as bs cs, Bool.xor_assoc]

theorem length_xorL : ∀ u v : List Bool, (xorL u v).length = min u.length v.length
  | [], _ => by simp [xorL]
  | _ :: _, [] => by simp [xorL]
  | a :: as, b :: bs => by
      simp only [xorL, List.length_cons, length_xorL as bs]
      omega

theorem length_xorL_eq {u v : List Bool} {n : Nat} (hu : u.length = n) (hv : v.length = n) :
    (xorL u v).length = n := by
  rw [length_xorL, hu, hv, Nat.min_self]

theorem xorL_self : ∀ u : List Bool, xorL u u = List.replicate u.length false
  | [] => rfl
  | a :: as => by
      simp only [xorL, Bool.xor_self, xorL_self as, List.length_cons, List.replicate_succ]

theorem xorL_zero_left : ∀ u : List Bool, xorL (List.replicate u.length false) u = u
  | [] => rfl
  | a :: as => by
      simp only [List.length_cons, List.replicate_succ, xorL, Bool.false_xor,
        xorL_zero_left as]

theorem xorL_zero_right (u : List Bool) : xorL u (List.replicate u.length false) = u := by
  rw [xorL_comm]; exact xorL_zero_left u

theorem dot_comm : ∀ u v : List Bool, dot u v = dot v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [dot, dot_comm as bs, Bool.and_comm a b]

theorem dot_zero_left : ∀ (n : Nat) (v : List Bool), dot (List.replicate n false) v = false
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: bs => by
      simp only [List.replicate_succ, dot, Bool.false_and, Bool.false_xor, dot_zero_left n bs]

theorem dot_zero_right (n : Nat) (v : List Bool) : dot v (List.replicate n false) = false := by
  rw [dot_comm]; exact dot_zero_left n v

theorem dot_xorL_right : ∀ u v w : List Bool, v.length = w.length →
    dot u (xorL v w) = (dot u v ^^ dot u w)
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | a :: as, b :: bs, c :: cs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [xorL, dot, dot_xorL_right as bs cs h]
      generalize dot as bs = u
      generalize dot as cs = v
      revert a b c u v
      decide

theorem dot_xorL_left (u v w : List Bool) (h : u.length = v.length) :
    dot (xorL u v) w = (dot u w ^^ dot v w) := by
  rw [dot_comm, dot_xorL_right w u v h, dot_comm w u, dot_comm w v]

/-- On lists of equal length, `dot (all ones) c` is the parity of `c`. -/
theorem dot_ones : ∀ c : List Bool, dot (List.replicate c.length true) c = par c
  | [] => rfl
  | b :: bs => by
      simp only [List.length_cons, List.replicate_succ, dot, Bool.true_and, par, dot_ones bs]

/-- Two lists of length `n` with the same inner product against every list of length `n` are
equal. -/
theorem dot_ext : ∀ (n : Nat) (u v : List Bool), u.length = n → v.length = n →
    (∀ c : List Bool, c.length = n → dot u c = dot v c) → u = v
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, hu, _, _ => absurd hu (Nat.succ_ne_zero _)
  | 0, [], _ :: _, _, hv, _ => absurd hv (Nat.succ_ne_zero _)
  | _ + 1, [], _, hu, _, _ => absurd hu.symm (Nat.succ_ne_zero _)
  | _ + 1, _ :: _, [], _, hv, _ => absurd hv.symm (Nat.succ_ne_zero _)
  | n + 1, a :: as, b :: bs, hu, hv, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
      have hab : a = b := by
        have := h (true :: List.replicate n false) (by simp)
        simp only [dot, Bool.and_true] at this
        rw [dot_zero_right, dot_zero_right] at this
        revert this
        cases a <;> cases b <;> decide
      have htail : as = bs := dot_ext n as bs hu hv (fun c hc => by
        have := h (false :: c) (by simp [hc])
        simp only [dot, Bool.and_false, Bool.false_xor] at this
        exact this)
      rw [hab, htail]

/-! ## The carrier -/

/-- A Pauli string `i^phase · ⊗_k X^(x_k) Z^(z_k)`; site 0 is the head of each list. -/
structure Pauli where
  phase : Fin 4
  x : List Bool
  z : List Bool
deriving DecidableEq, Repr

/-- `2` in `Fin 4` when the flag is set, else `0`: the phase of a sign `(-1)^flag`. -/
def sgn (b : Bool) : Fin 4 := if b then 2 else 0

/-- Product of two strings: `(X^x Z^z)(X^x' Z^z') = (-1)^(z · x') X^(x + x') Z^(z + z')`. -/
def mul (a b : Pauli) : Pauli :=
  ⟨a.phase + b.phase + sgn (dot a.z b.x), xorL a.x b.x, xorL a.z b.z⟩

/-- The negative of a string. -/
def neg (a : Pauli) : Pauli := ⟨a.phase + 2, a.x, a.z⟩

/-- Multiplication by `i^k`. -/
def smul (k : Fin 4) (a : Pauli) : Pauli := ⟨k + a.phase, a.x, a.z⟩

/-- The identity on `n` sites. -/
def ident (n : Nat) : Pauli := ⟨0, List.replicate n false, List.replicate n false⟩

/-- The symplectic form; `true` exactly when the two strings anticommute (`mul_swap`). -/
def symp (a b : Pauli) : Bool := dot a.z b.x ^^ dot a.x b.z

/-- The adjoint: `(i^p X^x Z^z)* = i^(-p) Z^z X^x = i^(-p) (-1)^(x · z) X^x Z^z`. -/
def adj (a : Pauli) : Pauli := ⟨-a.phase + sgn (dot a.x a.z), a.x, a.z⟩

/-- Hermiticity: the phase is odd exactly when `x · z` is odd. -/
def herm (a : Pauli) : Bool := (a.phase.val % 2 == 1) == dot a.x a.z

/-- Both lists have length `n`. -/
def Sized (n : Nat) (a : Pauli) : Prop := a.x.length = n ∧ a.z.length = n

/-- Action on a computational basis state `(phase, c)`:
`i^p X^x Z^z (i^q |c⟩) = i^(q + p) (-1)^(z · c) |c + x⟩`. -/
def act (a : Pauli) (m : Fin 4 × List Bool) : Fin 4 × List Bool :=
  (m.1 + a.phase + sgn (dot a.z m.2), xorL a.x m.2)

/-- A scalar factor `i^k` adds `k` to the phase of every image. -/
theorem act_smul (k : Fin 4) (a : Pauli) (m : Fin 4 × List Bool) :
    act (smul k a) m = ((act a m).1 + k, (act a m).2) := by
  have h : ∀ k q p r : Fin 4, q + (k + p) + r = q + p + r + k := by decide
  simp only [act, smul, h]

/-- `-a` acts as `a` followed by the scalar `-1 = i^2`. -/
theorem act_neg (a : Pauli) (m : Fin 4 × List Bool) :
    act (neg a) m = ((act a m).1 + 2, (act a m).2) := by
  have h : ∀ q p r : Fin 4, q + (p + 2) + r = q + p + r + 2 := by decide
  simp only [act, neg, h]

/-- One site of a Pauli word. -/
inductive Site where
  | I | X | Y | Z
deriving DecidableEq, Repr

/-- The string of a word: `Y = i X Z` contributes one power of `i`. -/
def ofWord : List Site → Pauli
  | [] => ⟨0, [], []⟩
  | s :: w =>
      let p := ofWord w
      match s with
      | .I => ⟨p.phase, false :: p.x, false :: p.z⟩
      | .X => ⟨p.phase, true :: p.x, false :: p.z⟩
      | .Y => ⟨p.phase + 1, true :: p.x, true :: p.z⟩
      | .Z => ⟨p.phase, false :: p.x, true :: p.z⟩

theorem pauli_ext {a b : Pauli} (h1 : a.phase = b.phase) (h2 : a.x = b.x) (h3 : a.z = b.z) :
    a = b := by
  cases a; cases b; simp_all

/-! ## Laws -/

/-- The commutation sign is the symplectic form. -/
theorem mul_swap (a b : Pauli) :
    mul b a = if symp a b then neg (mul a b) else mul a b := by
  have key : ∀ (p q : Fin 4) (u v : Bool),
      q + p + sgn v = (if (u ^^ v) then p + q + sgn u + 2 else p + q + sgn u) := by decide
  unfold symp
  rw [dot_comm a.x b.z]
  cases h : (dot a.z b.x ^^ dot b.z a.x) <;>
  · simp only [mul, neg, if_true, Bool.false_eq_true, if_false]
    apply pauli_ext
    · have := key a.phase b.phase (dot a.z b.x) (dot b.z a.x)
      rw [h] at this
      simpa using this
    · exact xorL_comm _ _
    · exact xorL_comm _ _

theorem commute_of_symp_false {a b : Pauli} (h : symp a b = false) : mul b a = mul a b := by
  rw [mul_swap, h]; rfl

theorem anticommute_of_symp_true {a b : Pauli} (h : symp a b = true) :
    mul b a = neg (mul a b) := by
  rw [mul_swap, h]; rfl

/-- A string is never its own negative, so commuting strings do not anticommute. -/
theorem anticommute_ne (a : Pauli) : a ≠ neg a := by
  intro h
  have h1 := congrArg Pauli.phase h
  simp only [neg] at h1
  have : ∀ p : Fin 4, p ≠ p + 2 := by decide
  exact this _ h1

theorem symp_comm (a b : Pauli) : symp a b = symp b a := by
  unfold symp
  rw [dot_comm a.z b.x, dot_comm a.x b.z, Bool.xor_comm]

theorem act_mul (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)
    (m : Fin 4 × List Bool) (hm : m.2.length = n) :
    act (mul a b) m = act a (act b m) := by
  have key : ∀ (q pa pb : Fin 4) (u v w : Bool),
      q + (pa + pb + sgn u) + sgn (v ^^ w) = q + pb + sgn w + pa + sgn (u ^^ v) := by decide
  simp only [act, mul]
  have h1 : dot (xorL a.z b.z) m.2 = (dot a.z m.2 ^^ dot b.z m.2) :=
    dot_xorL_left _ _ _ (by rw [ha.2, hb.2])
  have h2 : dot a.z (xorL b.x m.2) = (dot a.z b.x ^^ dot a.z m.2) :=
    dot_xorL_right _ _ _ (by rw [hb.1, hm])
  rw [h1, h2, xorL_assoc]
  congr 1
  exact key _ _ _ _ _ _

theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)
    (h : ∀ m : Fin 4 × List Bool, m.2.length = n → act a m = act b m) : a = b := by
  have h0 := h (0, List.replicate n false) (by simp)
  simp only [act, dot_zero_right, Prod.mk.injEq] at h0
  obtain ⟨hp, hx⟩ := h0
  have hp' : a.phase = b.phase := by
    have : ∀ p q : Fin 4, 0 + p + sgn false = 0 + q + sgn false → p = q := by decide
    exact this _ _ hp
  have hx' : a.x = b.x := by
    have e1 : xorL a.x (List.replicate n false) = a.x := by
      rw [← ha.1]; exact xorL_zero_right _
    have e2 : xorL b.x (List.replicate n false) = b.x := by
      rw [← hb.1]; exact xorL_zero_right _
    rw [e1, e2] at hx
    exact hx
  apply pauli_ext hp' hx'
  apply dot_ext n _ _ ha.2 hb.2
  intro c hc
  have hc' := congrArg Prod.fst (h (0, c) hc)
  simp only [act] at hc'
  rw [hp'] at hc'
  have : ∀ (p : Fin 4) (u v : Bool), 0 + p + sgn u = 0 + p + sgn v → u = v := by decide
  exact this _ _ _ hc'

theorem sized_mul {n : Nat} {a b : Pauli} (ha : Sized n a) (hb : Sized n b) :
    Sized n (mul a b) :=
  ⟨length_xorL_eq ha.1 hb.1, length_xorL_eq ha.2 hb.2⟩

theorem sized_ident (n : Nat) : Sized n (ident n) := by simp [Sized, ident]

theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b)
    (hc : Sized n c) : mul (mul a b) c = mul a (mul b c) := by
  have key : ∀ (pa pb pc : Fin 4) (u v w : Bool),
      pa + pb + sgn u + pc + sgn (v ^^ w) = pa + (pb + pc + sgn w) + sgn (u ^^ v) := by
    decide
  simp only [mul]
  apply pauli_ext
  · simp only
    rw [dot_xorL_left _ _ _ (by rw [ha.2, hb.2]), dot_xorL_right _ _ _ (by rw [hb.1, hc.1])]
    exact key _ _ _ _ _ _
  · exact xorL_assoc _ _ _
  · exact xorL_assoc _ _ _

theorem mul_ident_left (n : Nat) (a : Pauli) (ha : Sized n a) : mul (ident n) a = a := by
  simp only [mul, ident, dot_zero_left]
  apply pauli_ext
  · have : ∀ p : Fin 4, 0 + p + sgn false = p := by decide
    exact this _
  · rw [← ha.1]; exact xorL_zero_left _
  · rw [← ha.2]; exact xorL_zero_left _

theorem mul_ident_right (n : Nat) (a : Pauli) (ha : Sized n a) : mul a (ident n) = a := by
  simp only [mul, ident, dot_zero_right]
  apply pauli_ext
  · have : ∀ p : Fin 4, p + 0 + sgn false = p := by decide
    exact this _
  · rw [← ha.1]; exact xorL_zero_right _
  · rw [← ha.2]; exact xorL_zero_right _

/-- A string squares to the identity exactly when it is Hermitian; otherwise to `-1`. -/
theorem mul_self (n : Nat) (a : Pauli) (ha : Sized n a) :
    mul a a = if herm a then ident n else neg (ident n) := by
  have key : ∀ (p : Fin 4) (u : Bool),
      p + p + sgn u = (if ((p.val % 2 == 1) == u) then 0 else 0 + 2) := by decide
  have hzx : dot a.z a.x = dot a.x a.z := dot_comm _ _
  have hx : xorL a.x a.x = List.replicate n false := by rw [xorL_self, ha.1]
  have hz : xorL a.z a.z = List.replicate n false := by rw [xorL_self, ha.2]
  unfold herm
  cases h : ((a.phase.val % 2 == 1) == dot a.x a.z) <;>
  · simp only [mul, ident, neg, if_true, Bool.false_eq_true, if_false]
    apply pauli_ext _ hx hz
    have := key a.phase (dot a.x a.z)
    rw [h] at this
    rw [hzx]
    simpa using this

theorem adj_eq_self_iff (a : Pauli) : adj a = a ↔ herm a = true := by
  have key : ∀ (p : Fin 4) (u : Bool), (-p + sgn u = p) ↔ ((p.val % 2 == 1) == u) = true := by
    decide
  constructor
  · intro h
    have := congrArg Pauli.phase h
    exact (key a.phase (dot a.x a.z)).1 this
  · intro h
    exact pauli_ext ((key a.phase (dot a.x a.z)).2 h) rfl rfl

theorem symp_mul_right (n : Nat) (a b c : Pauli) (hb : Sized n b) (hc : Sized n c) :
    symp a (mul b c) = (symp a b ^^ symp a c) := by
  simp only [symp, mul]
  rw [dot_xorL_right _ _ _ (by rw [hb.1, hc.1]), dot_xorL_right _ _ _ (by rw [hb.2, hc.2])]
  cases dot a.z b.x <;> cases dot a.z c.x <;> cases dot a.x b.z <;> cases dot a.x c.z <;> rfl

theorem symp_mul_left (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b) :
    symp (mul a b) c = (symp a c ^^ symp b c) := by
  rw [symp_comm, symp_mul_right n c a b ha hb, symp_comm c a, symp_comm c b]

/-! ## Single-qubit fixtures -/

theorem y_eq_i_x_z : ofWord [.Y] = smul 1 (mul (ofWord [.X]) (ofWord [.Z])) := by decide

theorem single_qubit_table :
    mul (ofWord [.X]) (ofWord [.Y]) = smul 1 (ofWord [.Z]) ∧
    mul (ofWord [.Y]) (ofWord [.Z]) = smul 1 (ofWord [.X]) ∧
    mul (ofWord [.Z]) (ofWord [.X]) = smul 1 (ofWord [.Y]) ∧
    mul (ofWord [.Y]) (ofWord [.X]) = smul 3 (ofWord [.Z]) := by decide

theorem single_qubit_hermitian :
    herm (ofWord [.X]) = true ∧ herm (ofWord [.Y]) = true ∧ herm (ofWord [.Z]) = true ∧
    herm (smul 1 (ofWord [.Z])) = false := by decide

/-- `Y` on `|0⟩` gives `i |1⟩` and on `|1⟩` gives `-i |0⟩`: the matrix `[[0, -i], [i, 0]]`. -/
theorem y_matrix :
    act (ofWord [.Y]) (0, [false]) = (1, [true]) ∧
    act (ofWord [.Y]) (0, [true]) = (3, [false]) := by decide

/-- Pinned products, actions, adjoints and Hermiticity on two-site strings:
`(X⊗Z)(Z⊗Y) = -(Y⊗X)` and `(Y⊗Y)(Z⊗X) = X⊗Z`. -/
theorem carrier_fixtures :
    mul (ofWord [.X, .Z]) (ofWord [.Z, .Y]) = ⟨3, [true, true], [true, false]⟩ ∧
    mul (ofWord [.Y, .Y]) (ofWord [.Z, .X]) = ⟨0, [true, false], [false, true]⟩ ∧
    act (ofWord [.Y, .Z]) (1, [false, true]) = (0, [true, true]) ∧
    act (ofWord [.X, .Y]) (0, [true, true]) = (3, [false, false]) ∧
    adj (smul 1 (ofWord [.X, .Y])) = ⟨0, [true, true], [false, true]⟩ ∧
    herm (ofWord [.Y, .Y]) = true ∧ herm (smul 1 (ofWord [.X, .Z])) = false ∧
    symp (ofWord [.X, .Z]) (ofWord [.Z, .Y]) = false ∧
    symp (ofWord [.X, .I]) (ofWord [.X, .Z]) = false ∧
    symp (ofWord [.X, .I]) (ofWord [.Z, .Z]) = true := by decide

end WitnessedDifference.PauliStrings
