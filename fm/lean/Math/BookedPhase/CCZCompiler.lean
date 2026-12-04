import BookedPhase.AffineBook

/-!
# Booked-phase Round 4: the Clifford+CCZ compiler, with k = #CCZ

Core Lean only. Main theorems: `ccz_amplitude`, `ccz_book_count`.
CCZ gates must have three distinct indices (`gateOK`).
-/

namespace BookedPhase.CCZCompiler
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook

inductive Gate where
  | H (j : Nat)
  | S (j : Nat)
  | CX (c t : Nat)
  | CCZ (a b c : Nat)

def applyG : Gate → (List Bool → GI) → (List Bool → GI)
  | .H j, ψ => fun x =>
      gadd (ψ (x.set j false)) (gmul (ipow (2 * bn (getB x j))) (ψ (x.set j true)))
  | .S j, ψ => fun x => gmul (ipow (bn (getB x j))) (ψ x)
  | .CX c t, ψ => fun x => ψ (x.set t (xor (getB x t) (getB x c)))
  | .CCZ a b c, ψ => fun x =>
      gmul (ipow (2 * (bn (getB x a) * (bn (getB x b) * bn (getB x c))))) (ψ x)

def run (C : List Gate) (ψ : List Bool → GI) : List Bool → GI :=
  C.foldl (fun φ g => applyG g φ) ψ

def gateOK (q : Nat) : Gate → Bool
  | .H j => decide (j < q)
  | .S j => decide (j < q)
  | .CX c t => decide (c < q) && decide (t < q) && !(c == t)
  | .CCZ a b c => decide (a < q) && decide (b < q) && decide (c < q) &&
      !(a == b) && !(b == c) && !(a == c)

def cczCount : List Gate → Nat
  | [] => 0
  | .CCZ _ _ _ :: C => cczCount C + 1
  | _ :: C => cczCount C

structure PS2 where
  h : Nat
  wires : List Form
  lin : List (Nat × Form)
  quad : List (Form × Form)
  cub : List (Form × Form × Form)

def cubVal (l : List (Form × Form × Form)) (v : List Bool) : Nat :=
  l.foldr (fun t acc => 2 * (bn (fval t.1 v) * (bn (fval t.2.1 v) * bn (fval t.2.2 v))) + acc) 0

def phase2 (P : PS2) (v : List Bool) : Nat :=
  linVal P.lin v + quadVal P.quad v + cubVal P.cub v

def term2 (P : PS2) (x v : List Bool) : GI :=
  if weq P.wires v x then ipow (phase2 P v) else gzero

def val2 (P : PS2) (x : List Bool) : GI := gsum (allVecs P.h) (term2 P x)

def toPS (P : PS2) : PS := ⟨P.h, P.wires, P.lin, P.quad⟩

def step2 (P : PS2) : Gate → PS2
  | .S j => ⟨P.h, P.wires, (1, wire P.wires j) :: P.lin, P.quad, P.cub⟩
  | .CX c t => ⟨P.h, P.wires.set t (fxor (wire P.wires t) (wire P.wires c)), P.lin, P.quad, P.cub⟩
  | .H j => ⟨P.h + 1, (P.wires.map shiftF).set j newVar,
      P.lin.map (fun t => (t.1, shiftF t.2)),
      (shiftF (wire P.wires j), newVar) :: P.quad.map (fun t => (shiftF t.1, shiftF t.2)),
      P.cub.map (fun t => (shiftF t.1, shiftF t.2.1, shiftF t.2.2))⟩
  | .CCZ a b c => ⟨P.h, P.wires, P.lin, P.quad,
      (wire P.wires a, wire P.wires b, wire P.wires c) :: P.cub⟩

def ps2zero (q : Nat) : PS2 := ⟨0, List.replicate q zeroForm, [], [], []⟩

def compile (q : Nat) (C : List Gate) : PS2 := C.foldl step2 (ps2zero q)

theorem step2_len (q : Nat) (P : PS2) (g : Gate) (h : P.wires.length = q) :
    (step2 P g).wires.length = q := by
  cases g <;> simp [step2, h]

theorem cubVal_shift (l : List (Form × Form × Form)) (u : Bool) (v : List Bool) :
    cubVal (l.map (fun t => (shiftF t.1, shiftF t.2.1, shiftF t.2.2))) (u :: v) = cubVal l v := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [cubVal, List.map_cons, List.foldr_cons, fval_shift] at ih ⊢; rw [ih]

theorem val2_S (P : PS2) (j : Nat) (x : List Bool) (hj : j < x.length) :
    val2 (step2 P (.S j)) x = gmul (ipow (bn (getB x j))) (val2 P x) := by
  rw [show step2 P (.S j) = ⟨P.h, P.wires, (1, wire P.wires j) :: P.lin, P.quad, P.cub⟩ from rfl]
  unfold val2
  rw [← gsum_smul]
  apply gsum_congr
  intro v _
  unfold term2 phase2
  rw [linVal_cons]
  cases hw : weq P.wires v x
  · simp [gmul, gzero]
  · have := ((weq_iff P.wires v x).mp hw).2 j hj
    simp only [if_true, Nat.one_mul, this]
    rw [Nat.add_assoc, Nat.add_assoc, ipow_add, Nat.add_assoc]

theorem val2_CCZ (P : PS2) (a b c : Nat) (x : List Bool) (ha : a < x.length) (hb : b < x.length)
    (hc : c < x.length) :
    val2 (step2 P (.CCZ a b c)) x =
      gmul (ipow (2 * (bn (getB x a) * (bn (getB x b) * bn (getB x c))))) (val2 P x) := by
  rw [show step2 P (.CCZ a b c) = ⟨P.h, P.wires, P.lin, P.quad,
      (wire P.wires a, wire P.wires b, wire P.wires c) :: P.cub⟩ from rfl]
  unfold val2
  rw [← gsum_smul]
  apply gsum_congr
  intro v _
  unfold term2 phase2
  cases hw : weq P.wires v x
  · simp [gmul, gzero]
  · have hi := ((weq_iff P.wires v x).mp hw).2
    simp only [if_true, cubVal, List.foldr_cons]
    rw [hi a ha, hi b hb, hi c hc, ← ipow_add]
    apply ipow_congr
    omega

theorem weq_cx (P : PS2) (c t : Nat) (x v : List Bool) (hl : P.wires.length = x.length)
    (hc : c < x.length) (ht : t < x.length) (hct : c ≠ t) :
    weq (P.wires.set t (fxor (wire P.wires t) (wire P.wires c))) v x =
      weq P.wires v (x.set t (xor (getB x t) (getB x c))) := by
  apply Bool.eq_iff_iff.mpr
  rw [weq_iff, weq_iff, List.length_set, List.length_set]
  constructor
  · rintro ⟨_, hi⟩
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
  · rintro ⟨_, hi⟩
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

theorem val2_CX (P : PS2) (c t : Nat) (x : List Bool) (hl : P.wires.length = x.length)
    (hc : c < x.length) (ht : t < x.length) (hct : c ≠ t) :
    val2 (step2 P (.CX c t)) x = val2 P (x.set t (xor (getB x t) (getB x c))) := by
  rw [show step2 P (.CX c t) =
    ⟨P.h, P.wires.set t (fxor (wire P.wires t) (wire P.wires c)), P.lin, P.quad, P.cub⟩ from rfl]
  unfold val2
  apply gsum_congr
  intro v _
  unfold term2
  rw [weq_cx P c t x v hl hc ht hct]
  rfl

theorem val2_H (P : PS2) (j : Nat) (x : List Bool) (hl : P.wires.length = x.length)
    (hj : j < x.length) :
    val2 (step2 P (.H j)) x =
      gadd (val2 P (x.set j false)) (gmul (ipow (2 * bn (getB x j))) (val2 P (x.set j true))) := by
  rw [show step2 P (.H j) = ⟨P.h + 1, (P.wires.map shiftF).set j newVar,
      P.lin.map (fun t => (t.1, shiftF t.2)),
      (shiftF (wire P.wires j), newVar) :: P.quad.map (fun t => (shiftF t.1, shiftF t.2)),
      P.cub.map (fun t => (shiftF t.1, shiftF t.2.1, shiftF t.2.2))⟩ from rfl]
  unfold val2
  rw [allVecs, gsum_append, gsum_map, gsum_map, ← gsum_smul, gsum_add, gsum_add]
  apply gsum_congr
  intro v _
  unfold term2 phase2
  have hl' : (toPS P).wires.length = x.length := hl
  have e := weq_H (toPS P) j x v
  have e2 := weq_set_b (toPS P) j x v
  simp only [toPS] at e e2 hl'
  rw [e false hl' hj, e true hl' hj, e2 false hl' hj, e2 true hl' hj,
    linVal_shift, linVal_shift, quadVal_cons, quadVal_cons,
    quadVal_shift, quadVal_shift, cubVal_shift, cubVal_shift, fval_shift, fval_shift,
    fval_newVar, fval_newVar]
  generalize others { h := P.h, wires := P.wires, lin := P.lin, quad := P.quad } j x v = E
  generalize fval (wire P.wires j) v = w
  generalize linVal P.lin v = a
  generalize quadVal P.quad v = b
  generalize cubVal P.cub v = c
  have e0 : a + (2 * (bn w * bn false) + b) + c = 2 * (bn w * bn false) + (a + b + c) := by omega
  have e1 : a + (2 * (bn w * bn true) + b) + c = 2 * (bn w * bn true) + (a + b + c) := by omega
  rw [e0, e1]
  exact hpoint E w (getB x j) (a + b + c)

theorem step_correct (q : Nat) (g : Gate) (hg : gateOK q g = true) (P : PS2) (ψ : List Bool → GI)
    (hl : P.wires.length = q) (hinv : ∀ x, x.length = q → ψ x = val2 P x) :
    ∀ x, x.length = q → applyG g ψ x = val2 (step2 P g) x := by
  intro x hx
  cases g with
  | S j =>
    simp only [gateOK, decide_eq_true_eq] at hg
    simp only [applyG]
    rw [val2_S P j x (by omega), hinv x hx]
  | CX c t =>
    simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hg
    obtain ⟨⟨hc, ht⟩, hct⟩ := hg
    simp only [applyG]
    rw [val2_CX P c t x (by omega) (by omega) (by omega) hct, hinv _ (by simpa using hx)]
  | H j =>
    simp only [gateOK, decide_eq_true_eq] at hg
    simp only [applyG]
    rw [val2_H P j x (by omega) (by omega), hinv _ (by simpa using hx), hinv _ (by simpa using hx)]
  | CCZ a b c =>
    simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, _⟩, _⟩, _⟩ := hg
    simp only [applyG]
    rw [val2_CCZ P a b c x (by omega) (by omega) (by omega), hinv x hx]

theorem foldl_correct (q : Nat) : ∀ (C : List Gate), C.all (gateOK q) = true →
    ∀ (P : PS2) (ψ : List Bool → GI), P.wires.length = q →
    (∀ x, x.length = q → ψ x = val2 P x) →
    ∀ x, x.length = q → run C ψ x = val2 (C.foldl step2 P) x
  | [], _, P, ψ, _, hinv => by intro x hx; exact hinv x hx
  | g :: C, hC, P, ψ, hl, hinv => by
    simp only [List.all_cons, Bool.and_eq_true] at hC
    intro x hx
    exact foldl_correct q C hC.2 (step2 P g) (applyG g ψ) (step2_len q P g hl)
      (step_correct q g hC.1 P ψ hl hinv) x hx

theorem zero_correct2 (q : Nat) (x : List Bool) (hx : x.length = q) :
    zeroState q x = val2 (ps2zero q) x := by
  rw [zero_correct q x hx]
  rfl

theorem run_eq_val2 (q : Nat) (C : List Gate) (hC : C.all (gateOK q) = true)
    (x : List Bool) (hx : x.length = q) :
    run C (zeroState q) x = val2 (compile q C) x :=
  foldl_correct q C hC (ps2zero q) (zeroState q) (by simp [ps2zero]) (zero_correct2 q) x hx

def mkCubic : Nat → List (Form × Form × Form) → List (Nat × Form × Form)
  | _, [] => []
  | i, t :: ts => (i, t.2.1, t.2.2) :: mkCubic (i + 1) ts

def toCQ (P : PS2) (x : List Bool) : CQ :=
  ⟨⟨0, P.lin, P.quad, queryRows P.wires x⟩, P.cub.map (fun t => t.1), mkCubic 0 P.cub⟩

theorem wire_append_len (pre rest : List Form) (f : Form) :
    wire (pre ++ f :: rest) pre.length = f := by
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem cubicVal_mk (pre : List Form) (ts : List (Form × Form × Form)) (v : List Bool) :
    cubicVal (pre ++ ts.map (fun t => t.1)) (mkCubic pre.length ts) v = cubVal ts v := by
  induction ts generalizing pre with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, mkCubic, cubicVal, cubVal, List.foldr_cons] at ih ⊢
    rw [wire_append_len]
    have := ih (pre ++ [t.1])
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at this
    rw [this]

theorem val2_eq_cqAmp (P : PS2) (x : List Bool) (hl : P.wires.length = x.length) :
    val2 P x = cqAmp P.h (toCQ P x) := by
  unfold val2 cqAmp
  apply gsum_congr
  intro v _
  unfold term2 cqTerm toCQ phase2
  simp only [pval, Nat.zero_add]
  rw [rowsOK_query P.wires x v hl]
  have := cubicVal_mk [] P.cub v
  simp only [List.nil_append, List.length_nil] at this
  rw [this]

theorem compile_len (q : Nat) (C : List Gate) : (compile q C).wires.length = q := by
  unfold compile
  suffices h : ∀ (C : List Gate) (P : PS2), P.wires.length = q →
      (C.foldl step2 P).wires.length = q from h C (ps2zero q) (by simp [ps2zero])
  intro C
  induction C with
  | nil => intro P h; exact h
  | cons g C ih => intro P h; exact ih _ (step2_len q P g h)

/-- CLIFFORD+CCZ AMPLITUDES (unnormalised). -/
theorem ccz_amplitude (q : Nat) (C : List Gate) (hC : C.all (gateOK q) = true)
    (x : List Bool) (hx : x.length = q) :
    run C (zeroState q) x = bookedEvalCQ (compile q C).h (toCQ (compile q C) x) := by
  rw [run_eq_val2 q C hC x hx, bookedEvalCQ_correct,
    val2_eq_cqAmp _ _ (by rw [compile_len, hx])]

theorem cub_count : ∀ (C : List Gate) (P : PS2),
    (C.foldl step2 P).cub.length = P.cub.length + cczCount C
  | [], P => rfl
  | g :: C, P => by
    rw [List.foldl_cons, cub_count C (step2 P g)]
    cases g <;> simp [step2, cczCount] <;> omega

theorem ccz_book_count (q : Nat) (C : List Gate) (x : List Bool) :
    (toCQ (compile q C) x).book.length = cczCount C := by
  simp only [toCQ, List.length_map, compile]
  rw [cub_count]
  simp [ps2zero]

def hcczh : List Gate := [.H 0, .H 1, .H 2, .CCZ 0 1 2, .H 0, .H 1, .H 2]
theorem hcczh_000 : bookedEvalCQ (compile 3 hcczh).h (toCQ (compile 3 hcczh) [false, false, false])
    = (6, 0) := by decide
theorem hcczh_k : (toCQ (compile 3 hcczh) [false, false, false]).book.length = 1 := by decide

end BookedPhase.CCZCompiler
