import BookedPhase.AQEval

/-!
# Booked-phase Round 1: the Clifford compiler (booked set B = ∅)

Core Lean only. Intended axioms: at most `propext` and `Quot.sound`.

Circuits over `q` qubits with gates `H j`, `S j`, `CX c t`; unnormalised state-vector semantics.
Main theorems: `run_eq_psVal`, `clifford_amplitude`.
-/

namespace BookedPhase.Clifford
open BookedPhase.Kernel BookedPhase.AQEval

/-! ## Gate semantics -/

inductive Gate where
  | H (j : Nat)
  | S (j : Nat)
  | CX (c t : Nat)

def applyG : Gate → (List Bool → GI) → (List Bool → GI)
  | .H j, ψ => fun x =>
      gadd (ψ (x.set j false)) (gmul (ipow (2 * bn (getB x j))) (ψ (x.set j true)))
  | .S j, ψ => fun x => gmul (ipow (bn (getB x j))) (ψ x)
  | .CX c t, ψ => fun x => ψ (x.set t (xor (getB x t) (getB x c)))

def run (C : List Gate) (ψ : List Bool → GI) : List Bool → GI :=
  C.foldl (fun φ g => applyG g φ) ψ

def zeroState (q : Nat) (x : List Bool) : GI :=
  if (x.length == q) && x.all (fun b => b == false) then (1, 0) else gzero

def gateOK (q : Nat) : Gate → Bool
  | .H j => decide (j < q)
  | .S j => decide (j < q)
  | .CX c t => decide (c < q) && decide (t < q) && !(c == t)

/-! ## Path sums -/

structure PS where
  h : Nat
  wires : List Form
  lin : List (Nat × Form)
  quad : List (Form × Form)

def weq : List Form → List Bool → List Bool → Bool
  | f :: fs, v, b :: xs => (fval f v == b) && weq fs v xs
  | [], _, [] => true
  | _, _, _ => false

def psPhase (P : PS) (v : List Bool) : Nat := linVal P.lin v + quadVal P.quad v

def psTerm (P : PS) (x v : List Bool) : GI :=
  if weq P.wires v x then ipow (psPhase P v) else gzero

def psVal (P : PS) (x : List Bool) : GI := gsum (allVecs P.h) (psTerm P x)

def shiftF (f : Form) : Form := ⟨f.const, false :: f.coef⟩
def newVar : Form := ⟨false, [true]⟩

theorem fval_shift (f : Form) (u : Bool) (v : List Bool) : fval (shiftF f) (u :: v) = fval f v := by
  simp [fval, shiftF, dot]

theorem fval_newVar (u : Bool) (v : List Bool) : fval newVar (u :: v) = u := by
  cases u <;> simp [fval, newVar, dot]

def wire (ws : List Form) (j : Nat) : Form := ws.getD j zeroForm

def psStep (P : PS) : Gate → PS
  | .S j => ⟨P.h, P.wires, (1, wire P.wires j) :: P.lin, P.quad⟩
  | .CX c t => ⟨P.h, P.wires.set t (fxor (wire P.wires t) (wire P.wires c)), P.lin, P.quad⟩
  | .H j => ⟨P.h + 1, (P.wires.map shiftF).set j newVar,
      P.lin.map (fun t => (t.1, shiftF t.2)),
      (shiftF (wire P.wires j), newVar) :: P.quad.map (fun t => (shiftF t.1, shiftF t.2))⟩

def ps0 (q : Nat) : PS := ⟨0, List.replicate q zeroForm, [], []⟩

def compile (q : Nat) (C : List Gate) : PS := C.foldl psStep (ps0 q)

/-! ## Index lemmas -/

theorem weq_iff : ∀ (ws : List Form) (v x : List Bool),
    weq ws v x = true ↔
      (ws.length = x.length ∧ ∀ i, i < x.length → fval (wire ws i) v = getB x i)
  | [], v, [] => ⟨fun _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun _ => rfl⟩
  | [], v, b :: xs => by
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨h, _⟩; simp only [List.length_nil, List.length_cons] at h; omega
  | f :: fs, v, [] => by
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨h, _⟩; simp only [List.length_nil, List.length_cons] at h; omega
  | f :: fs, v, b :: xs => by
    simp only [weq, Bool.and_eq_true, beq_iff_eq, weq_iff fs v xs, List.length_cons]
    constructor
    · rintro ⟨h0, hl, hi⟩
      refine ⟨by omega, ?_⟩
      intro i hi'
      cases i with
      | zero => simpa [wire, getB] using h0
      | succ i => simpa [wire, getB] using hi i (by omega)
    · rintro ⟨hl, hi⟩
      refine ⟨by simpa [wire, getB] using hi 0 (by omega), by omega, ?_⟩
      intro i hi'
      simpa [wire, getB] using hi (i + 1) (by omega)

theorem getB_set (x : List Bool) (j i : Nat) (b : Bool) (hj : j < x.length) :
    getB (x.set j b) i = if i = j then b else getB x i := by
  unfold getB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

theorem wire_set (ws : List Form) (j i : Nat) (a : Form) (hj : j < ws.length) :
    wire (ws.set j a) i = if i = j then a else wire ws i := by
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

theorem wire_map_shift (ws : List Form) (i : Nat) (u : Bool) (v : List Bool) :
    fval (wire (ws.map shiftF) i) (u :: v) = fval (wire ws i) v := by
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[i]? with
  | none => simp [fval_zero]
  | some f => simp [fval_shift]

theorem linVal_shift (l : List (Nat × Form)) (u : Bool) (v : List Bool) :
    linVal (l.map (fun t => (t.1, shiftF t.2))) (u :: v) = linVal l v := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, linVal_cons, fval_shift, ih]

theorem quadVal_shift (l : List (Form × Form)) (u : Bool) (v : List Bool) :
    quadVal (l.map (fun t => (shiftF t.1, shiftF t.2))) (u :: v) = quadVal l v := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, quadVal_cons, fval_shift, ih]

theorem ipow_add_small : ∀ a, a < 4 → ∀ b, b < 4 → ipow (a + b) = gmul (ipow a) (ipow b) := by
  decide

theorem ipow_add (a b : Nat) : ipow (a + b) = gmul (ipow a) (ipow b) := by
  rw [ipow_congr (b := a % 4 + b % 4) (by omega), ipow_mod a, ipow_mod b]
  exact ipow_add_small _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem psStep_len (q : Nat) (P : PS) (g : Gate) (h : P.wires.length = q) :
    (psStep P g).wires.length = q := by
  cases g <;> simp [psStep, h]

/-! ## Gate lemmas -/

theorem psVal_S (P : PS) (j : Nat) (x : List Bool) (hl : P.wires.length = x.length)
    (hj : j < x.length) :
    psVal (psStep P (.S j)) x = gmul (ipow (bn (getB x j))) (psVal P x) := by
  rw [show psStep P (.S j) = ⟨P.h, P.wires, (1, wire P.wires j) :: P.lin, P.quad⟩ from rfl]
  unfold psVal
  rw [← gsum_smul]
  apply gsum_congr
  intro v _
  unfold psTerm psPhase
  rw [linVal_cons]
  cases hw : weq P.wires v x
  · simp [gmul, gzero]
  · have := ((weq_iff P.wires v x).mp hw).2 j hj
    simp only [if_true, Nat.one_mul, this]
    rw [Nat.add_assoc, ipow_add]

theorem psVal_CX (P : PS) (c t : Nat) (x : List Bool) (hl : P.wires.length = x.length)
    (hc : c < x.length) (ht : t < x.length) (hct : c ≠ t) :
    psVal (psStep P (.CX c t)) x = psVal P (x.set t (xor (getB x t) (getB x c))) := by
  rw [show psStep P (.CX c t) =
    ⟨P.h, P.wires.set t (fxor (wire P.wires t) (wire P.wires c)), P.lin, P.quad⟩ from rfl]
  unfold psVal
  apply gsum_congr
  intro v _
  unfold psTerm
  have hiff : weq (P.wires.set t (fxor (wire P.wires t) (wire P.wires c))) v x =
      weq P.wires v (x.set t (xor (getB x t) (getB x c))) := by
    apply Bool.eq_iff_iff.mpr
    rw [weq_iff, weq_iff, List.length_set, List.length_set]
    constructor
    · rintro ⟨hl', hi⟩
      refine ⟨hl, ?_⟩
      intro i hi'
      rw [getB_set x t i _ ht]
      have hci := hi c hc
      rw [wire_set _ _ _ _ (by omega), if_neg hct] at hci
      by_cases hit : i = t
      · subst hit
        have := hi i hi'
        rw [wire_set _ _ _ _ (by omega), if_pos rfl, fval_fxor, hci] at this
        rw [if_pos rfl, ← this]
        cases fval (wire P.wires i) v <;> cases getB x c <;> rfl
      · have := hi i hi'
        rw [wire_set _ _ _ _ (by omega), if_neg hit] at this
        rw [if_neg hit, this]
    · rintro ⟨hl', hi⟩
      refine ⟨by simpa using hl, ?_⟩
      intro i hi'
      rw [wire_set _ _ _ _ (by omega)]
      have hci := hi c hc
      rw [getB_set x t c _ ht, if_neg hct] at hci
      by_cases hit : i = t
      · subst hit
        have := hi i hi'
        rw [getB_set x i i _ ht, if_pos rfl] at this
        rw [if_pos rfl, fval_fxor, this, hci]
        cases getB x i <;> cases getB x c <;> rfl
      · have := hi i hi'
        rw [getB_set x t i _ ht, if_neg hit] at this
        rw [if_neg hit, this]
  rw [hiff]
  rfl

/-- `E`: all wires other than `j` match `x`. -/
def others (P : PS) (j : Nat) (x v : List Bool) : Bool :=
  weq (P.wires.set j (bitForm (getB x j))) v x

theorem weq_set_b (P : PS) (j : Nat) (x v : List Bool) (b : Bool) (hl : P.wires.length = x.length)
    (hj : j < x.length) :
    weq P.wires v (x.set j b) = (others P j x v && (fval (wire P.wires j) v == b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [others, Bool.and_eq_true, beq_iff_eq]
  rw [weq_iff, weq_iff, List.length_set, List.length_set]
  constructor
  · rintro ⟨_, hi⟩
    have hjj := hi j (by simpa using hj)
    rw [getB_set x j j _ hj, if_pos rfl] at hjj
    refine ⟨⟨hl, ?_⟩, hjj⟩
    intro i hi'
    rw [wire_set _ _ _ _ (by omega)]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, fval_bitForm]
    · have := hi i (by simpa using hi')
      rw [getB_set x j i _ hj, if_neg hij] at this
      rw [if_neg hij, this]
  · rintro ⟨⟨_, hi⟩, hjb⟩
    refine ⟨by simpa using hl, ?_⟩
    intro i hi'
    rw [getB_set x j i _ hj]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hjb]
    · have := hi i hi'
      rw [wire_set _ _ _ _ (by omega), if_neg hij] at this
      rw [if_neg hij, this]

theorem weq_H (P : PS) (j : Nat) (x v : List Bool) (u : Bool) (hl : P.wires.length = x.length)
    (hj : j < x.length) :
    weq ((P.wires.map shiftF).set j newVar) (u :: v) x = (others P j x v && (u == getB x j)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [others, Bool.and_eq_true, beq_iff_eq]
  rw [weq_iff, weq_iff, List.length_set, List.length_set, List.length_map]
  constructor
  · rintro ⟨_, hi⟩
    have hjj := hi j hj
    rw [wire_set _ _ _ _ (by rw [List.length_map]; omega), if_pos rfl, fval_newVar] at hjj
    refine ⟨⟨hl, ?_⟩, hjj⟩
    intro i hi'
    rw [wire_set _ _ _ _ (by omega)]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, fval_bitForm]
    · have := hi i hi'
      rw [wire_set _ _ _ _ (by rw [List.length_map]; omega), if_neg hij, wire_map_shift] at this
      rw [if_neg hij, this]
  · rintro ⟨⟨_, hi⟩, hjb⟩
    refine ⟨hl, ?_⟩
    intro i hi'
    rw [wire_set _ _ _ _ (by rw [List.length_map]; omega)]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, fval_newVar, hjb]
    · have := hi i hi'
      rw [wire_set _ _ _ _ (by omega), if_neg hij] at this
      rw [if_neg hij, wire_map_shift, this]

theorem gzero_add (a : GI) : gadd gzero a = a := by
  cases a; simp [gadd, gzero]

theorem gmul_one_left (a : GI) : gmul (1, 0) a = a := by
  cases a; simp [gmul]

theorem hpoint (E w xj : Bool) (p : Nat) :
    gadd (if (E && (false == xj)) = true then ipow (2 * (bn w * bn false) + p) else gzero)
      (if (E && (true == xj)) = true then ipow (2 * (bn w * bn true) + p) else gzero) =
    gadd (if (E && (w == false)) = true then ipow p else gzero)
      (gmul (ipow (2 * bn xj)) (if (E && (w == true)) = true then ipow p else gzero)) := by
  cases E <;> cases w <;> cases xj <;>
    simp [bn, gadd_zero, gzero_add, gmul_gzero, ipow_add, gmul_one_left] <;>
    first | rfl | rw [show ipow 0 = ((1 : Int), (0 : Int)) from rfl, gmul_one_left]

theorem psVal_H (P : PS) (j : Nat) (x : List Bool) (hl : P.wires.length = x.length)
    (hj : j < x.length) :
    psVal (psStep P (.H j)) x =
      gadd (psVal P (x.set j false)) (gmul (ipow (2 * bn (getB x j))) (psVal P (x.set j true))) := by
  rw [show psStep P (.H j) = ⟨P.h + 1, (P.wires.map shiftF).set j newVar,
      P.lin.map (fun t => (t.1, shiftF t.2)),
      (shiftF (wire P.wires j), newVar) :: P.quad.map (fun t => (shiftF t.1, shiftF t.2))⟩ from rfl]
  unfold psVal
  rw [allVecs, gsum_append, gsum_map, gsum_map, ← gsum_smul, gsum_add, gsum_add]
  apply gsum_congr
  intro v _
  simp only [psTerm, psPhase]
  rw [weq_H P j x v false hl hj, weq_H P j x v true hl hj, weq_set_b P j x v false hl hj,
    weq_set_b P j x v true hl hj, linVal_shift, linVal_shift, quadVal_cons, quadVal_cons,
    quadVal_shift, quadVal_shift, fval_shift, fval_shift, fval_newVar, fval_newVar]
  rw [Nat.add_left_comm (linVal P.lin v) _ (quadVal P.quad v),
    Nat.add_left_comm (linVal P.lin v) _ (quadVal P.quad v)]
  exact hpoint _ _ _ _

/-! ## Compiler correctness -/

theorem step_correct (q : Nat) (g : Gate) (hg : gateOK q g = true) (P : PS) (ψ : List Bool → GI)
    (hl : P.wires.length = q) (hinv : ∀ x, x.length = q → ψ x = psVal P x) :
    ∀ x, x.length = q → applyG g ψ x = psVal (psStep P g) x := by
  intro x hx
  cases g with
  | S j =>
    simp only [gateOK, decide_eq_true_eq] at hg
    simp only [applyG]
    rw [psVal_S P j x (by omega) (by omega), hinv x hx]
  | CX c t =>
    simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hg
    obtain ⟨⟨hc, ht⟩, hct⟩ := hg
    simp only [applyG]
    rw [psVal_CX P c t x (by omega) (by omega) (by omega) hct,
      hinv _ (by simpa using hx)]
  | H j =>
    simp only [gateOK, decide_eq_true_eq] at hg
    simp only [applyG]
    rw [psVal_H P j x (by omega) (by omega), hinv _ (by simpa using hx),
      hinv _ (by simpa using hx)]

theorem foldl_correct (q : Nat) : ∀ (C : List Gate), C.all (gateOK q) = true →
    ∀ (P : PS) (ψ : List Bool → GI), P.wires.length = q →
    (∀ x, x.length = q → ψ x = psVal P x) →
    ∀ x, x.length = q → run C ψ x = psVal (C.foldl psStep P) x
  | [], _, P, ψ, _, hinv => by intro x hx; exact hinv x hx
  | g :: C, hC, P, ψ, hl, hinv => by
    simp only [List.all_cons, Bool.and_eq_true] at hC
    intro x hx
    exact foldl_correct q C hC.2 (psStep P g) (applyG g ψ) (psStep_len q P g hl)
      (step_correct q g hC.1 P ψ hl hinv) x hx

theorem zero_correct (q : Nat) (x : List Bool) (hx : x.length = q) :
    zeroState q x = psVal (ps0 q) x := by
  simp only [psVal, ps0, allVecs, gsum, psTerm, psPhase, linVal, quadVal, gadd_zero, List.foldr]
  have hw : weq (List.replicate q zeroForm) [] x =
      ((x.length == q) && x.all (fun b => b == false)) := by
    apply Bool.eq_iff_iff.mpr
    rw [weq_iff, List.length_replicate]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    constructor
    · rintro ⟨hq, hi⟩
      refine ⟨hq.symm, ?_⟩
      intro b hb
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hb
      have := hi i hi'
      have hw0 : fval (wire (List.replicate q zeroForm) i) [] = false := by
        unfold wire
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> simp [fval_zero]
      rw [hw0] at this
      simp [getB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] at this
      simp [← this]
    · rintro ⟨hq, hall⟩
      refine ⟨hq.symm, ?_⟩
      intro i hi'
      have hw0 : fval (wire (List.replicate q zeroForm) i) [] = false := by
        unfold wire
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> simp [fval_zero]
      rw [hw0]
      have := hall x[i] (List.getElem_mem hi')
      simp [getB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      simpa using this
  unfold zeroState
  rw [hw]
  rfl

/-- COMPILER CORRECTNESS. -/
theorem run_eq_psVal (q : Nat) (C : List Gate) (hC : C.all (gateOK q) = true)
    (x : List Bool) (hx : x.length = q) :
    run C (zeroState q) x = psVal (compile q C) x :=
  foldl_correct q C hC (ps0 q) (zeroState q) (by simp [ps0]) (zero_correct q) x hx

/-! ## From a path sum to the AQ evaluator (B = ∅) -/

def queryRows : List Form → List Bool → List Form
  | f :: fs, b :: xs => fxor f (bitForm b) :: queryRows fs xs
  | _, _ => []

def toAQ (P : PS) (x : List Bool) : AQ := ⟨0, P.lin, P.quad, queryRows P.wires x⟩

theorem rowsOK_query : ∀ (ws : List Form) (x v : List Bool), ws.length = x.length →
    rowsOK (queryRows ws x) v = weq ws v x
  | [], [], v, _ => rfl
  | f :: fs, b :: xs, v, h => by
    show (!fval (fxor f (bitForm b)) v && rowsOK (queryRows fs xs) v) = ((fval f v == b) && weq fs v xs)
    rw [rowsOK_query fs xs v (by simpa using h), fval_fxor, fval_bitForm]
    cases fval f v <;> cases b <;> rfl
  | [], _ :: _, _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], _, h => by simp only [List.length_nil, List.length_cons] at h; omega

theorem psVal_eq_aqAmp (P : PS) (x : List Bool) (hl : P.wires.length = x.length) :
    psVal P x = aqAmp P.h (toAQ P x) := by
  unfold psVal aqAmp
  apply gsum_congr
  intro v _
  simp only [psTerm, aterm, toAQ, pval, psPhase, Nat.zero_add]
  rw [rowsOK_query P.wires x v hl]

theorem compile_len (q : Nat) (C : List Gate) : (compile q C).wires.length = q := by
  unfold compile
  suffices h : ∀ (C : List Gate) (P : PS), P.wires.length = q → (C.foldl psStep P).wires.length = q from
    h C (ps0 q) (by simp [ps0])
  intro C
  induction C with
  | nil => intro P h; exact h
  | cons g C ih => intro P h; exact ih _ (psStep_len q P g h)

/-- GOTTESMAN-KNILL FOR AMPLITUDES (unnormalised). -/
theorem clifford_amplitude (q : Nat) (C : List Gate) (hC : C.all (gateOK q) = true)
    (x : List Bool) (hx : x.length = q) :
    run C (zeroState q) x = eval (compile q C).h (toAQ (compile q C) x) := by
  rw [run_eq_psVal q C hC x hx, eval_correct, psVal_eq_aqAmp _ _ (by rw [compile_len, hx])]

/-! ## Fixtures -/

theorem bell_00 : eval (compile 2 [.H 0, .CX 0 1]).h (toAQ (compile 2 [.H 0, .CX 0 1]) [false, false])
    = (1, 0) := by decide
theorem bell_01 : eval (compile 2 [.H 0, .CX 0 1]).h (toAQ (compile 2 [.H 0, .CX 0 1]) [false, true])
    = (0, 0) := by decide
theorem bell_11 : eval (compile 2 [.H 0, .CX 0 1]).h (toAQ (compile 2 [.H 0, .CX 0 1]) [true, true])
    = (1, 0) := by decide
theorem hsh_0 : eval (compile 1 [.H 0, .S 0, .H 0]).h (toAQ (compile 1 [.H 0, .S 0, .H 0]) [false])
    = (1, 1) := by decide
theorem hsh_1 : eval (compile 1 [.H 0, .S 0, .H 0]).h (toAQ (compile 1 [.H 0, .S 0, .H 0]) [true])
    = (1, -1) := by decide
theorem hsh_semantics : run [.H 0, .S 0, .H 0] (zeroState 1) [false] = (1, 1) := by decide

end BookedPhase.Clifford
