# Items 1 and 2: normalised semantics and Clifford+CCZ map equivalence. Referee packet

Core Lean 4.33.0, axioms ⊆ {propext, Quot.sound}. Files are under `lean/`.

## Item 1: `Normalised.lean`
* `projEquivU q C1 C2 := projEquiv q C1 C2 && (N2 · 2^{h1} == N1 · 2^{h2})`. Here Ni is the Choi
  norm ‖run Ci‖² (an AQ evaluation) and hi = hCount Ci.
* `projEquivU_correct`: accepts iff C1 is not the zero map and ∃ a b ≠ 0 with
  a·run C1 = b·run C2 on all basis inputs and outputs, and |a|²·2^{h1} = |b|²·2^{h2}.
* Interpretation: U_C = run C / (√2)^{h(C)}, so U1 = z·U2 with z = (b/a)(√2)^{h2−h1}, and the second
  equation is exactly |z| = 1. No field containing √2 is defined, so the integer equation *is* the
  stated semantics.
* Fixtures: HH = I, (SH)³ = e^{iπ/4}I, S ≠ I.

## Item 2: `ChoiCCZ.lean`
* Clifford+CCZ circuits (`CCZCompiler.Gate`; CCZ needs distinct indices).
* `choiInnerCCZ_correct`: Σ_x Σ_y conj⟨y|C1|x⟩⟨y|C2|x⟩ equals `bookedEvalCQ` on one CQ presentation
  `bigCQ`, which carries both circuits' cubic terms. Each cubic term books one wire form.
* `bigCQ_book`: the number of booked forms is #CCZ1 + #CCZ2, so there are 2^(#CCZ1+#CCZ2) AQ
  branches.
* `projEquivCCZ_correct` (projective) and `projEquivCCZU_correct` (normalised, unit-modulus scalar)
  have the same statements as the Clifford versions.
* Fixtures: CCZ² = I, CCZ ≠ I, CCZ(0,1,2) = CCZ(2,0,1), Toffoli² = I. The last uses H on the target
  around CCZ.

## Questions
1. Is anything unsound, or mis-scoped? Consider especially:
   * whether the integer encoding of "unit-modulus scalar" is faithful (both directions);
   * whether the CCZ Choi presentation double-counts or mis-signs cubic terms (q2 + 3q1 with cubic
     parts even);
   * whether the "C1 nonzero" clause still matters;
   * whether the branch-count statement is an honest cost bound.
2. Independent check, if you can: compare `projEquivCCZU` with brute-force normalised matrices on
   small random Clifford+CCZ circuits (q ≤ 3).
3. Is this known? Is anything new beyond the formal artifact? What is the single most valuable next
   step?

Separate proved, imported and speculative. Under 450 words.

## Lean source: Normalised.lean
```lean
import ProjEquiv

/-!
# Item 1: normalised maps, equal up to a global phase

Core Lean only. Intended axioms: at most `propext` and `Quot.sound`.

`run C` is the circuit with unnormalised Hadamards, so the normalised map is
`U_C = run C / (√2)^{h(C)}`, with `h(C) = hCount C`. The normalised maps of `C1` and `C2` agree up
to a scalar `z` of modulus one exactly when there are nonzero Gaussian integers `a, b` with

  a · run C1 = b · run C2      and      |a|² · 2^{h1} = |b|² · 2^{h2},

taking `z = (b / a) · (√2)^{h2 − h1}`. The second equation is `|z| = 1`. This integer encoding is
used as the semantics: no field containing √2 is needed, and nothing about `run` is assumed beyond
its definition.

`projEquivU` adds one exact integer check, `‖C2‖² · 2^{h1} = ‖C1‖² · 2^{h2}`, to the Round-20
procedure. `projEquivU_correct` proves it decides equality of the normalised maps up to a
unit-modulus scalar, for non-zero maps.
-/

namespace Normalised
open BookedPhase AQEval Clifford AffineBook Equiv CircEquiv Choi ProjEquiv

def projEquivU (q : Nat) (C1 C2 : List Gate) : Bool :=
  projEquiv q C1 C2 &&
    ((choiEval q C2 C2).1 * 2 ^ hCount C1 == (choiEval q C1 C1).1 * 2 ^ hCount C2)

theorem nrm_scale {α : Type} (L : List α) (f g : α → GI) (a b : GI)
    (h : ∀ z, z ∈ L → gmul a (f z) = gmul b (g z)) :
    gn a * nrm L f = gn b * nrm L g := by
  unfold nrm
  rw [← isum_smul, ← isum_smul]
  apply isum_congr; intro z hz
  rw [← gn_mul, ← gn_mul, h z hz]

/-- NORMALISED EQUIVALENCE UP TO A GLOBAL PHASE, certified. -/
theorem projEquivU_correct (q : Nat) (C1 C2 : List Gate) (h1 : C1.all (gateOK q) = true)
    (h2 : C2.all (gateOK q) = true) :
    projEquivU q C1 C2 = true ↔
      (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ run C1 (basisState x) y ≠ gzero) ∧
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
        (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
          gmul a (run C1 (basisState x) y) = gmul b (run C2 (basisState x) y)) ∧
        gn a * 2 ^ hCount C1 = gn b * 2 ^ hCount C2 := by
  have hpe := projEquiv_correct q C1 C2 h1 h2
  unfold projEquivU
  rw [Bool.and_eq_true, hpe, beq_iff_eq, ← nrm_choi q C1 h1, ← nrm_choi q C2 h2]
  -- abbreviations
  have toPairs : ∀ a b : GI, (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
      gmul a (run C1 (basisState x) y) = gmul b (run C2 (basisState x) y)) →
      ∀ p, p ∈ pairs q → gmul a (entry C1 p) = gmul b (entry C2 p) :=
    fun a b h p hp => h p.1 p.2 ((mem_pairs q p).mp hp).1 ((mem_pairs q p).mp hp).2
  generalize hN1 : nrm (pairs q) (entry C1) = N1
  generalize hN2 : nrm (pairs q) (entry C2) = N2
  generalize hcount1 : (2 : Int) ^ hCount C1 = P1
  generalize hcount2 : (2 : Int) ^ hCount C2 = P2
  have hP1 : 0 < P1 := by rw [← hcount1]; exact Int.pow_pos (by decide)
  have hP2 : 0 < P2 := by rw [← hcount2]; exact Int.pow_pos (by decide)
  constructor
  · rintro ⟨⟨hnz, a, b, ha, hb, h⟩, hN⟩
    -- a ‖f‖² relation, then rescale (a, b) by (b̄ … ) is not needed: use the CS witnesses directly
    have e1 := nrm_scale (pairs q) (entry C1) (entry C2) a b (toPairs a b h)
    rw [hN1, hN2] at e1
    have hN1pos : 0 < N1 := by
      rw [← hN1]; exact (nrm_pos_iff _ _).mpr (by
        obtain ⟨x, y, hx, hy, hne⟩ := hnz
        exact ⟨(x, y), (mem_pairs q _).mpr ⟨hx, hy⟩, hne⟩)
    -- |a|² N1 = |b|² N2 and N2 P1 = N1 P2 give |a|² P1 = |b|² P2
    refine ⟨hnz, a, b, ha, hb, h, ?_⟩
    have ga := gn_pos a ha
    have gb := gn_pos b hb
    generalize gn a = A at *
    generalize gn b = B at *
    -- A N1 = B N2 ;  N2 P1 = N1 P2   ⇒   N1 (A P1) = N1 (B P2)
    have : N1 * (A * P1) = N1 * (B * P2) := by
      have k1 : N1 * (A * P1) = (A * N1) * P1 := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have k2 : N1 * (B * P2) = B * (N1 * P2) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k1, k2, e1, ← hN]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  · rintro ⟨hnz, a, b, ha, hb, h, hab⟩
    refine ⟨⟨hnz, a, b, ha, hb, h⟩, ?_⟩
    have e1 := nrm_scale (pairs q) (entry C1) (entry C2) a b (toPairs a b h)
    rw [hN1, hN2] at e1
    have gb := gn_pos b hb
    generalize gn a = A at *
    generalize gn b = B at *
    -- B (N2 P1) = (A N1) P1 = N1 (A P1) = N1 (B P2) = B (N1 P2)
    have : B * (N2 * P1) = B * (N1 * P2) := by
      have k1 : B * (N2 * P1) = (B * N2) * P1 := by
        simp only [Int.mul_assoc]
      rw [k1, ← e1]
      have k2 : A * N1 * P1 = N1 * (A * P1) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k2, hab]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) this

/-! ## Fixtures: phase-equal, scale-equal, and scale-different -/

/-- `HH = I` as normalised maps. -/
theorem hh_id_U : projEquivU 1 [.H 0, .H 0] [] = true := by decide
/-- `(SH)^3 = e^{iπ/4} I` as normalised maps. -/
theorem sh3_id_U : projEquivU 1 [.H 0, .S 0, .H 0, .S 0, .H 0, .S 0] [] = true := by decide
/-- `S ≠ I`. -/
theorem s_vs_id_U : projEquivU 1 [.S 0] [] = false := by decide

end Normalised
```
## Lean source: ChoiCCZ.lean
```lean
import Normalised

/-!
# Item 2: map equivalence for Clifford+CCZ circuits

Core Lean only. Intended axioms: at most `propext` and `Quot.sound`.

For H/S/CX/CCZ circuits `C1, C2` on `q` qubits, the Choi inner product
`Σ_x Σ_y conj⟨y|C1|x⟩ · ⟨y|C2|x⟩` is the amplitude of one CQ presentation `bigCQ` (an AQ part plus
the cubic terms of both circuits, each booking one wire form), on `h1 + h2 + q` variables
(`choiInnerCCZ_correct`). It is evaluated by `bookedEvalCQ` with exactly `2^(#CCZ1 + #CCZ2)` AQ
branches (`bigCQ_book`).

`projEquivCCZ_correct`: three such evaluations decide whether the two maps agree up to one nonzero
scalar. `projEquivCCZU_correct`: with the extra integer check, the *normalised* maps agree up to a
scalar of modulus one.
-/

namespace ChoiCCZ
open BookedPhase AQEval Clifford AffineBook Equiv CircEquiv Choi ProjEquiv CCZCompiler

/-! ## Symbolic inputs for path sums with cubic terms -/

def basisPS2 (x : List Bool) : PS2 := ⟨0, x.map bitForm, [], [], []⟩
def inPS2 (q : Nat) : PS2 := ⟨q, (List.range q).map unitF, [], [], []⟩

theorem basis2_correct (x z : List Bool) : basisState x z = val2 (basisPS2 x) z := by
  rw [basis_correct]; rfl

def Rel2 (x : List Bool) (Pin Px : PS2) : Prop :=
  Pin.h = Px.h + x.length ∧ Pin.wires.length = Px.wires.length ∧ Px.wires.length = x.length ∧
  ∀ v, v.length = Px.h →
    (∀ i, fval (wire Pin.wires i) (v ++ x) = fval (wire Px.wires i) v) ∧
    phase2 Pin (v ++ x) = phase2 Px v

theorem rel2_init (x : List Bool) : Rel2 x (inPS2 x.length) (basisPS2 x) := by
  obtain ⟨a, b, c, d⟩ := rel_init x
  refine ⟨a, b, c, fun v hv => ⟨(d v hv).1, ?_⟩⟩
  have := (d v hv).2
  simp only [phase2, inPS2, basisPS2, cubVal, List.foldr]
  simp only [psPhase, inPS, basisPS] at this
  omega

theorem rel2H_wire (x : List Bool) (Pin Px : PS2) (j : Nat) (hj : j < x.length)
    (hlw : Pin.wires.length = Px.wires.length) (hlx : Px.wires.length = x.length)
    (u : Bool) (v : List Bool) (h1 : ∀ i, fval (wire Pin.wires i) (v ++ x) = fval (wire Px.wires i) v)
    (i : Nat) :
    fval (wire (step2 Pin (.H j)).wires i) ((u :: v) ++ x) =
      fval (wire (step2 Px (.H j)).wires i) (u :: v) := by
  simp only [step2, List.cons_append]
  rw [wire_set _ _ _ _ (by rw [List.length_map]; omega),
    wire_set _ _ _ _ (by rw [List.length_map]; omega)]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, fval_newVar, fval_newVar]
  · rw [if_neg hij, if_neg hij, wire_map_shift, wire_map_shift, h1 i]

theorem rel2H_phase (Pin Px : PS2) (j : Nat) (u : Bool) (v x : List Bool)
    (h1 : ∀ i, fval (wire Pin.wires i) (v ++ x) = fval (wire Px.wires i) v)
    (h2 : phase2 Pin (v ++ x) = phase2 Px v) :
    phase2 (step2 Pin (.H j)) ((u :: v) ++ x) = phase2 (step2 Px (.H j)) (u :: v) := by
  simp only [step2, phase2, List.cons_append, linVal_shift, quadVal_cons, quadVal_shift,
    cubVal_shift, fval_shift, fval_newVar, h1 j]
  simp only [phase2] at h2
  omega

theorem rel2_step (x : List Bool) (Pin Px : PS2) (g : CCZCompiler.Gate)
    (hg : CCZCompiler.gateOK x.length g = true)
    (hr : Rel2 x Pin Px) : Rel2 x (step2 Pin g) (step2 Px g) := by
  obtain ⟨hh, hlw, hlx, hv⟩ := hr
  cases g with
  | S j =>
    refine ⟨hh, hlw, hlx, fun v hv' => ⟨(hv v hv').1, ?_⟩⟩
    have := hv v hv'
    simp only [step2, phase2, linVal_cons, this.1 j]
    simp only [phase2] at this
    omega
  | CX c t =>
    simp only [CCZCompiler.gateOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hg
    obtain ⟨⟨hc, ht⟩, _⟩ := hg
    refine ⟨hh, by simp [step2, hlw], by simp [step2, hlx], fun v hv' => ⟨?_, (hv v hv').2⟩⟩
    intro i
    simp only [step2]
    rw [wire_set _ _ _ _ (by omega), wire_set _ _ _ _ (by omega)]
    by_cases hit : i = t
    · rw [if_pos hit, if_pos hit]
      simp only [fval_fxor, (hv v hv').1 t, (hv v hv').1 c]
    · rw [if_neg hit, if_neg hit]
      exact (hv v hv').1 i
  | CCZ a b c =>
    refine ⟨hh, hlw, hlx, fun v hv' => ⟨(hv v hv').1, ?_⟩⟩
    have := hv v hv'
    simp only [step2, phase2, cubVal, List.foldr_cons, this.1 a, this.1 b, this.1 c]
    simp only [phase2, cubVal] at this
    omega
  | H j =>
    simp only [CCZCompiler.gateOK, decide_eq_true_eq] at hg
    refine ⟨by simp [step2, hh]; omega, by simp [step2, hlw], by simp [step2, hlx], ?_⟩
    intro v' hv'
    match v', hv' with
    | [], hv' => exact absurd hv' (by simp only [step2, List.length_nil]; omega)
    | u :: v, hv' =>
      have hv2 : v.length = Px.h := by
        simp only [step2, List.length_cons] at hv'; omega
      have hvv := hv v hv2
      exact ⟨fun i => rel2H_wire x Pin Px j hg hlw hlx u v hvv.1 i,
        rel2H_phase Pin Px j u v x hvv.1 hvv.2⟩

theorem rel2_foldl (x : List Bool) : ∀ (C : List CCZCompiler.Gate),
    C.all (CCZCompiler.gateOK x.length) = true →
    ∀ (Pin Px : PS2), Rel2 x Pin Px → Rel2 x (C.foldl step2 Pin) (C.foldl step2 Px)
  | [], _, _, _, h => h
  | g :: C, hC, Pin, Px, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hC
    exact rel2_foldl x C hC.2 _ _ (rel2_step x Pin Px g hC.1 h)

def hCount2 : List CCZCompiler.Gate → Nat
  | [] => 0
  | .H _ :: C => hCount2 C + 1
  | _ :: C => hCount2 C

theorem foldl_h2 : ∀ (C : List CCZCompiler.Gate) (P : PS2), (C.foldl step2 P).h = P.h + hCount2 C
  | [], P => rfl
  | g :: C, P => by
    rw [List.foldl_cons, foldl_h2 C]
    cases g <;> simp [step2, hCount2] <;> omega

theorem foldl_len2 (q : Nat) : ∀ (C : List CCZCompiler.Gate) (P : PS2), P.wires.length = q →
    (C.foldl step2 P).wires.length = q
  | [], P, h => h
  | g :: C, P, h => foldl_len2 q C (step2 P g) (step2_len q P g h)

/-! ## The Choi inner-product presentation with cubic terms -/

def mid3 (h1 h2 : Nat) (t : Form × Form × Form) : Form × Form × Form :=
  (midF h1 h2 t.1, midF h1 h2 t.2.1, midF h1 h2 t.2.2)
def right3 (h1 : Nat) (t : Form × Form × Form) : Form × Form × Form :=
  (rightF h1 t.1, rightF h1 t.2.1, rightF h1 t.2.2)

def allCub (P1 P2 : PS2) (H1 H2 : Nat) : List (Form × Form × Form) :=
  P1.cub.map (mid3 H1 H2) ++ P2.cub.map (right3 H1)

def bigCQ (P1 P2 : PS2) (H1 H2 : Nat) : CQ :=
  ⟨bigAQ (toPS P1) (toPS P2) H1 H2, (allCub P1 P2 H1 H2).map (fun t => t.1),
   mkCubic 0 (allCub P1 P2 H1 H2)⟩

theorem cubVal_append (a b : List (Form × Form × Form)) (v : List Bool) :
    cubVal (a ++ b) v = cubVal a v + cubVal b v := by
  induction a with
  | nil => simp [cubVal]
  | cons t rest ih => simp only [List.cons_append, cubVal, List.foldr_cons] at ih ⊢; rw [ih]; omega

theorem cubVal_map (g : Form × Form × Form → Form × Form × Form) (l : List (Form × Form × Form))
    (y z : List Bool)
    (hg : ∀ t, fval (g t).1 y = fval t.1 z ∧ fval (g t).2.1 y = fval t.2.1 z ∧
      fval (g t).2.2 y = fval t.2.2 z) :
    cubVal (l.map g) y = cubVal l z := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, cubVal, List.foldr_cons] at ih ⊢
    rw [ih, (hg t).1, (hg t).2.1, (hg t).2.2]

theorem cubVal_even (l : List (Form × Form × Form)) (v : List Bool) : cubVal l v % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [cubVal, List.foldr_cons] at ih ⊢; omega

/-- The pointwise kernel of the inner product of two basis-input path sums. -/
def K (P1 P2 : PS2) (v1 v2 : List Bool) : GI :=
  if weq P2.wires v2 (P1.wires.map (fun f => fval f v1)) then
    ipow (phase2 P2 v2 + 3 * phase2 P1 v1) else gzero

theorem cqTerm_big (Pin1 Pin2 P1 P2 : PS2) (x v1 v2 : List Bool)
    (r1 : Rel2 x Pin1 P1) (r2 : Rel2 x Pin2 P2) (h1 : v1.length = P1.h) (h2 : v2.length = P2.h) :
    cqTerm (bigCQ Pin1 Pin2 P1.h P2.h) (v1 ++ (v2 ++ x)) = K P1 P2 v1 v2 := by
  obtain ⟨_, l1w, l1x, e1⟩ := r1
  obtain ⟨_, l2w, l2x, e2⟩ := r2
  have m1 : ∀ f, fval (midF P1.h P2.h f) (v1 ++ (v2 ++ x)) = fval f (v1 ++ x) := fun f => by
    rw [← h1, ← h2]; exact fval_midF f v1 v2 x
  have m2 : ∀ f, fval (rightF P1.h f) (v1 ++ (v2 ++ x)) = fval f (v2 ++ x) := fun f => by
    rw [← h1]; exact fval_rightF f v1 (v2 ++ x)
  -- rows
  have hrows : rowsOK (bigCQ Pin1 Pin2 P1.h P2.h).aq.rows (v1 ++ (v2 ++ x)) =
      weq P2.wires v2 (P1.wires.map (fun f => fval f v1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bigCQ, bigAQ, toPS]
    rw [matchRows_iff _ _ _ (by simp; omega), weq_iff]
    simp only [List.length_map]
    constructor
    · intro h
      refine ⟨by omega, fun i hi => ?_⟩
      have := h i (by omega)
      rw [wire_map_val _ _ _ _ (fval_zero_mid _ _ _), wire_map_val _ _ _ _ (fval_zero_right _ _),
        m1, m2, (e1 v1 h1).1 i, (e2 v2 h2).1 i] at this
      rw [getB_map_fval]; exact this.symm
    · rintro ⟨_, h⟩ i hi
      have := h i (by omega)
      rw [getB_map_fval] at this
      rw [wire_map_val _ _ _ _ (fval_zero_mid _ _ _), wire_map_val _ _ _ _ (fval_zero_right _ _),
        m1, m2, (e1 v1 h1).1 i, (e2 v2 h2).1 i]
      exact this.symm
  -- phase
  have hphase : (pval (bigCQ Pin1 Pin2 P1.h P2.h).aq (v1 ++ (v2 ++ x)) +
      cubicVal (bigCQ Pin1 Pin2 P1.h P2.h).book (bigCQ Pin1 Pin2 P1.h P2.h).cubic (v1 ++ (v2 ++ x))) % 4 =
      (phase2 P2 v2 + 3 * phase2 P1 v1) % 4 := by
    have hm := cubicVal_mk [] (allCub Pin1 Pin2 P1.h P2.h) (v1 ++ (v2 ++ x))
    simp only [List.nil_append, List.length_nil] at hm
    simp only [bigCQ]
    rw [hm]
    have p1 := (e1 v1 h1).2
    have p2 := (e2 v2 h2).2
    have he := Equiv.quadVal_even Pin1.quad (v1 ++ x)
    have hc := cubVal_even Pin1.cub (v1 ++ x)
    have c1 : cubVal (Pin1.cub.map (mid3 P1.h P2.h)) (v1 ++ (v2 ++ x)) = cubVal Pin1.cub (v1 ++ x) :=
      cubVal_map _ _ _ _ (fun t => ⟨m1 _, m1 _, m1 _⟩)
    have c2 : cubVal (Pin2.cub.map (right3 P1.h)) (v1 ++ (v2 ++ x)) = cubVal Pin2.cub (v2 ++ x) :=
      cubVal_map _ _ _ _ (fun t => ⟨m2 _, m2 _, m2 _⟩)
    simp only [phase2] at p1 p2 ⊢
    simp only [allCub, cubVal_append, c1, c2, pval, bigAQ, toPS, linVal_append, quadVal_append,
      linVal_map _ _ _ _ m2, linVal_map3 _ _ _ _ m1, quadVal_map _ _ _ _ m2, quadVal_map _ _ _ _ m1]
    omega
  unfold cqTerm K
  rw [hrows, ipow_congr hphase]

theorem inner_kernel (q : Nat) (P1 P2 : PS2) (h1 : P1.wires.length = q) (h2 : P2.wires.length = q)
    (v1 v2 : List Bool) :
    gsum (allVecs q) (fun y => gmul (gconj (term2 P1 y v1)) (term2 P2 y v2)) = K P1 P2 v1 v2 := by
  have hd := gsum_delta P1.wires v1 (fun y => gmul (gconj (ipow (phase2 P1 v1))) (term2 P2 y v2))
  rw [h1] at hd
  have e : gsum (allVecs q) (fun y => gmul (gconj (term2 P1 y v1)) (term2 P2 y v2)) =
      gsum (allVecs q) (fun s => if weq P1.wires v1 s = true then
        gmul (gconj (ipow (phase2 P1 v1))) (term2 P2 s v2) else gzero) := by
    apply gsum_congr; intro y _
    unfold term2
    cases weq P1.wires v1 y
    · simp [gmul, gconj, gzero]
    · rfl
  rw [e, hd]
  unfold term2 K
  cases weq P2.wires v2 (P1.wires.map (fun f => fval f v1))
  · simp [gmul, gconj, gzero]
  · simp only [if_true]; rw [conj_ipow]

def choiSumCCZ (q : Nat) (C1 C2 : List CCZCompiler.Gate) : GI :=
  gsum (allVecs q) (fun x => gsum (allVecs q) (fun y =>
    gmul (gconj (CCZCompiler.run C1 (basisState x) y)) (CCZCompiler.run C2 (basisState x) y)))

def choiCQ (q : Nat) (C1 C2 : List CCZCompiler.Gate) : CQ :=
  bigCQ (C1.foldl step2 (inPS2 q)) (C2.foldl step2 (inPS2 q)) (hCount2 C1) (hCount2 C2)

def choiEvalCCZ (q : Nat) (C1 C2 : List CCZCompiler.Gate) : GI :=
  bookedEvalCQ (hCount2 C1 + (hCount2 C2 + q)) (choiCQ q C1 C2)

/-- The number of AQ branches is `2^(#CCZ1 + #CCZ2)`. -/
theorem bigCQ_book (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    (choiCQ q C1 C2).book.length = cczCount C1 + cczCount C2 := by
  simp only [choiCQ, bigCQ, allCub, List.length_map, List.length_append, cub_count]
  simp [inPS2]

theorem choiInnerCCZ_correct (q : Nat) (C1 C2 : List CCZCompiler.Gate)
    (hC1 : C1.all (CCZCompiler.gateOK q) = true) (hC2 : C2.all (CCZCompiler.gateOK q) = true) :
    choiEvalCCZ q C1 C2 = choiSumCCZ q C1 C2 := by
  unfold choiEvalCCZ choiSumCCZ
  rw [bookedEvalCQ_correct, cqAmp, allVecs_add3]
  rw [gsum_congr _ _ _ (fun v1 _ => gsum_comm _ _ _), gsum_comm]
  apply gsum_congr; intro x hx
  have hxl := length_of_mem_allVecs q x hx
  subst hxl
  have r1 := rel2_foldl x C1 hC1 _ _ (rel2_init x)
  have r2 := rel2_foldl x C2 hC2 _ _ (rel2_init x)
  have e1 : (C1.foldl step2 (basisPS2 x)).h = hCount2 C1 := by rw [foldl_h2]; simp [basisPS2]
  have e2 : (C2.foldl step2 (basisPS2 x)).h = hCount2 C2 := by rw [foldl_h2]; simp [basisPS2]
  have wl1 : (C1.foldl step2 (basisPS2 x)).wires.length = x.length := r1.2.2.1
  have wl2 : (C2.foldl step2 (basisPS2 x)).wires.length = x.length := r2.2.2.1
  have run_eq : ∀ C : List CCZCompiler.Gate, C.all (CCZCompiler.gateOK x.length) = true →
      ∀ y, y ∈ allVecs x.length →
      CCZCompiler.run C (basisState x) y = val2 (C.foldl step2 (basisPS2 x)) y := by
    intro C hC y hy
    exact CCZCompiler.foldl_correct x.length C hC (basisPS2 x) (basisState x)
      (by simp [basisPS2]) (fun z _ => basis2_correct x z) y (length_of_mem_allVecs _ y hy)
  -- the y-sum of conj(Σ_v1) · Σ_v2 becomes a double sum of kernels
  have hy : gsum (allVecs x.length) (fun y =>
      gmul (gconj (CCZCompiler.run C1 (basisState x) y)) (CCZCompiler.run C2 (basisState x) y)) =
      gsum (allVecs (hCount2 C1)) (fun v1 => gsum (allVecs (hCount2 C2)) (fun v2 =>
        K (C1.foldl step2 (basisPS2 x)) (C2.foldl step2 (basisPS2 x)) v1 v2)) := by
    rw [gsum_congr _ _ _ (fun y hy => by rw [run_eq C1 hC1 y hy, run_eq C2 hC2 y hy])]
    unfold val2
    rw [e1, e2]
    have step : ∀ y, gmul (gconj (gsum (allVecs (hCount2 C1)) (term2 (C1.foldl step2 (basisPS2 x)) y)))
        (gsum (allVecs (hCount2 C2)) (term2 (C2.foldl step2 (basisPS2 x)) y)) =
        gsum (allVecs (hCount2 C1)) (fun v1 => gsum (allVecs (hCount2 C2)) (fun v2 =>
          gmul (gconj (term2 (C1.foldl step2 (basisPS2 x)) y v1))
            (term2 (C2.foldl step2 (basisPS2 x)) y v2))) := by
      intro y
      rw [gconj_gsum, ← gsum_smul_right]
      apply gsum_congr; intro v1 _
      rw [← gsum_smul]
    rw [gsum_congr _ _ _ (fun y _ => step y), gsum_comm]
    apply gsum_congr; intro v1 _
    rw [gsum_comm]
    apply gsum_congr; intro v2 _
    exact inner_kernel x.length _ _ wl1 wl2 v1 v2
  rw [hy]
  apply gsum_congr; intro v1 hv1
  apply gsum_congr; intro v2 hv2
  have hl1 : v1.length = (C1.foldl step2 (basisPS2 x)).h := by
    rw [e1]; exact length_of_mem_allVecs _ _ hv1
  have hl2 : v2.length = (C2.foldl step2 (basisPS2 x)).h := by
    rw [e2]; exact length_of_mem_allVecs _ _ hv2
  unfold choiCQ
  rw [← e1, ← e2]
  exact cqTerm_big _ _ _ _ x v1 v2 r1 r2 hl1 hl2

/-! ## The decision procedures -/

def entry2 (C : List CCZCompiler.Gate) (p : List Bool × List Bool) : GI :=
  CCZCompiler.run C (basisState p.1) p.2

theorem ip_choi2 (q : Nat) (C1 C2 : List CCZCompiler.Gate)
    (h1 : C1.all (CCZCompiler.gateOK q) = true) (h2 : C2.all (CCZCompiler.gateOK q) = true) :
    ip (pairs q) (entry2 C1) (entry2 C2) = choiEvalCCZ q C1 C2 := by
  rw [choiInnerCCZ_correct q C1 C2 h1 h2, ip, gsum_pairs]; rfl

theorem nrm_choi2 (q : Nat) (C : List CCZCompiler.Gate) (h : C.all (CCZCompiler.gateOK q) = true) :
    nrm (pairs q) (entry2 C) = (choiEvalCCZ q C C).1 := by
  rw [← ip_choi2 q C C h h, ip, gsum_fst]
  exact isum_congr _ _ _ (fun z _ => (gn_eq _).symm)

def projEquivCCZ (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Bool :=
  decide (0 < (choiEvalCCZ q C1 C1).1) && decide (0 < (choiEvalCCZ q C2 C2).1) &&
    (gn (choiEvalCCZ q C1 C2) == (choiEvalCCZ q C1 C1).1 * (choiEvalCCZ q C2 C2).1)

theorem pairs_conv (q : Nat) (f g : List Bool × List Bool → GI) (a b : GI) :
    (∀ x y, x ∈ allVecs q → y ∈ allVecs q → gmul a (f (x, y)) = gmul b (g (x, y))) ↔
      ∀ p, p ∈ pairs q → gmul a (f p) = gmul b (g p) := by
  constructor
  · intro h ⟨x, y⟩ hp; exact h x y ((mem_pairs q _).mp hp).1 ((mem_pairs q _).mp hp).2
  · intro h x y hx hy; exact h (x, y) ((mem_pairs q _).mpr ⟨hx, hy⟩)

/-- CLIFFORD+CCZ MAP EQUIVALENCE UP TO A SCALAR, certified. -/
theorem projEquivCCZ_correct (q : Nat) (C1 C2 : List CCZCompiler.Gate)
    (h1 : C1.all (CCZCompiler.gateOK q) = true) (h2 : C2.all (CCZCompiler.gateOK q) = true) :
    projEquivCCZ q C1 C2 = true ↔
      (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ CCZCompiler.run C1 (basisState x) y ≠ gzero) ∧
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧ ∀ x y, x ∈ allVecs q → y ∈ allVecs q →
        gmul a (CCZCompiler.run C1 (basisState x) y) = gmul b (CCZCompiler.run C2 (basisState x) y) := by
  simp only [projEquivCCZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [← nrm_choi2 q C1 h1, ← nrm_choi2 q C2 h2, ← ip_choi2 q C1 C2 h1 h2]
  have key : (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ CCZCompiler.run C1 (basisState x) y ≠ gzero) ↔
      0 < nrm (pairs q) (entry2 C1) := by
    rw [nrm_pos_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hne⟩; exact ⟨(x, y), (mem_pairs q _).mpr ⟨hx, hy⟩, hne⟩
    · rintro ⟨⟨x, y⟩, hp, hne⟩; exact ⟨x, y, ((mem_pairs q _).mp hp).1, ((mem_pairs q _).mp hp).2, hne⟩
  rw [key]
  constructor
  · rintro ⟨⟨hN1, hN2⟩, hcs⟩
    obtain ⟨a, b, ha, hb, h⟩ := (cs_equality _ _ _ hN1 hN2).mp hcs
    exact ⟨hN1, a, b, ha, hb, (pairs_conv q (entry2 C1) (entry2 C2) a b).mpr h⟩
  · rintro ⟨hN1, a, b, ha, hb, h⟩
    have h' := (pairs_conv q (entry2 C1) (entry2 C2) a b).mp h
    have hN2 : 0 < nrm (pairs q) (entry2 C2) := by
      obtain ⟨z, hz, hne⟩ := (nrm_pos_iff _ _).mp hN1
      apply (nrm_pos_iff _ _).mpr
      refine ⟨z, hz, fun hg => ?_⟩
      have h0 := h' z hz
      rw [hg] at h0
      exact gmul_ne_zero a _ ha hne (by rw [h0]; simp [gmul, gzero])
    exact ⟨⟨hN1, hN2⟩, (cs_equality _ _ _ hN1 hN2).mpr ⟨a, b, ha, hb, h'⟩⟩

/-- Normalised version: equal up to a scalar of modulus one. -/
def projEquivCCZU (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Bool :=
  projEquivCCZ q C1 C2 &&
    ((choiEvalCCZ q C2 C2).1 * 2 ^ hCount2 C1 == (choiEvalCCZ q C1 C1).1 * 2 ^ hCount2 C2)

theorem projEquivCCZU_correct (q : Nat) (C1 C2 : List CCZCompiler.Gate)
    (h1 : C1.all (CCZCompiler.gateOK q) = true) (h2 : C2.all (CCZCompiler.gateOK q) = true) :
    projEquivCCZU q C1 C2 = true ↔
      (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ CCZCompiler.run C1 (basisState x) y ≠ gzero) ∧
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
        (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
          gmul a (CCZCompiler.run C1 (basisState x) y) = gmul b (CCZCompiler.run C2 (basisState x) y)) ∧
        gn a * 2 ^ hCount2 C1 = gn b * 2 ^ hCount2 C2 := by
  have hpe := projEquivCCZ_correct q C1 C2 h1 h2
  unfold projEquivCCZU
  rw [Bool.and_eq_true, hpe, beq_iff_eq, ← nrm_choi2 q C1 h1, ← nrm_choi2 q C2 h2]
  have toP : ∀ a b : GI, (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
      gmul a (CCZCompiler.run C1 (basisState x) y) = gmul b (CCZCompiler.run C2 (basisState x) y)) →
      ∀ p, p ∈ pairs q → gmul a (entry2 C1 p) = gmul b (entry2 C2 p) :=
    fun a b h => (pairs_conv q (entry2 C1) (entry2 C2) a b).mp h
  generalize hN1 : nrm (pairs q) (entry2 C1) = N1
  generalize hN2 : nrm (pairs q) (entry2 C2) = N2
  generalize hc1 : (2 : Int) ^ hCount2 C1 = P1
  generalize hc2 : (2 : Int) ^ hCount2 C2 = P2
  have hP1 : 0 < P1 := by rw [← hc1]; exact Int.pow_pos (by decide)
  constructor
  · rintro ⟨⟨hnz, a, b, ha, hb, h⟩, hN⟩
    have e1 := Normalised.nrm_scale (pairs q) (entry2 C1) (entry2 C2) a b (toP a b h)
    rw [hN1, hN2] at e1
    have hN1pos : 0 < N1 := by
      rw [← hN1]; exact (nrm_pos_iff _ _).mpr (by
        obtain ⟨x, y, hx, hy, hne⟩ := hnz
        exact ⟨(x, y), (mem_pairs q _).mpr ⟨hx, hy⟩, hne⟩)
    refine ⟨hnz, a, b, ha, hb, h, ?_⟩
    generalize gn a = A at *
    generalize gn b = B at *
    have : N1 * (A * P1) = N1 * (B * P2) := by
      have k1 : N1 * (A * P1) = (A * N1) * P1 := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have k2 : N1 * (B * P2) = B * (N1 * P2) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k1, k2, e1, ← hN]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  · rintro ⟨hnz, a, b, ha, hb, h, hab⟩
    refine ⟨⟨hnz, a, b, ha, hb, h⟩, ?_⟩
    have e1 := Normalised.nrm_scale (pairs q) (entry2 C1) (entry2 C2) a b (toP a b h)
    rw [hN1, hN2] at e1
    have gb := gn_pos b hb
    generalize gn a = A at *
    generalize gn b = B at *
    have : B * (N2 * P1) = B * (N1 * P2) := by
      have k1 : B * (N2 * P1) = (B * N2) * P1 := by simp only [Int.mul_assoc]
      rw [k1, ← e1]
      have k2 : A * N1 * P1 = N1 * (A * P1) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k2, hab]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) this

/-! ## Fixtures -/

/-- CCZ is diagonal: CCZ · CCZ = I. -/
theorem ccz_sq_id : projEquivCCZU 3 [.CCZ 0 1 2, .CCZ 0 1 2] [] = true := by decide
/-- CCZ is not the identity. -/
theorem ccz_not_id : projEquivCCZU 3 [.CCZ 0 1 2] [] = false := by decide
/-- CCZ is symmetric in its three qubits. -/
theorem ccz_symm : projEquivCCZU 3 [.CCZ 0 1 2] [.CCZ 2 0 1] = true := by decide
/-- Hadamard on the target turns CCZ into a Toffoli; doing it twice is the identity. -/
theorem toffoli_sq_id :
    projEquivCCZU 3 [.H 2, .CCZ 0 1 2, .H 2, .H 2, .CCZ 0 1 2, .H 2] [] = true := by decide
/-- Two booked forms here: the branch count is `2^(1+1) = 4`. -/
theorem ccz_branches : (choiCQ 3 [.CCZ 0 1 2] [.CCZ 2 0 1]).book.length = 2 := by decide

end ChoiCCZ
```
