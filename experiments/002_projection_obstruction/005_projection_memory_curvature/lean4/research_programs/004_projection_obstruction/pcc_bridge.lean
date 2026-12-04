/-
  PCC packet — Setting F: PO-000 bridge at the set/action level.

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  F1  `descends_iff_invariant_section`, `tbar_realizes`
  F2  `witness_refutes_descent` (alias of C2 machinery)
  F3  `tbar_one`, `tbar_mul`, `tbar_unique`
  F4  `defect_refutes_descent`
  F5  NON-THEOREM + mechanized counterexample `Clamp3`: zero semigroup defect
      on the selected section does NOT imply exact descent.
  F6  discrete lawful analog `FiberFlip`: nonzero fiber motion (normal
      leakage analog) with invariant kernel, exact descent, and NO witness —
      normal leakage ≠ returning causal obstruction. PO-000's own Banach
      counterexample (§3.1, "Counterexample to the stronger non-invariance
      claim": shear semigroup on ℝ² with ℓ∞ norm, M the x-axis,
      Π(x,y) = (x,0), S_t = id on M while T_t leaves M) is preserved by
      citation in the packet prose; NO Banach derivative is mechanized here.
      PO-000's differential residual (I − DΠ_m)Am may later serve as a local
      sufficient diagnostic only under separately declared hypotheses
      (see the packet paper proof §F6).

  AuthorityEffect: None.
-/
import «004_pcc_obstruction»

namespace PCC

universe u v w

variable {C : Type u} {X : Type v} {Mdl : Type w}

/-! ## F1–F4: retraction with a section -/

section Retraction

variable (M : MAction C X) (P : X → Mdl)

/-- Section-built reduced candidate `T̄ c m := Π (c • s m)`. -/
def Tbar (s : Mdl → X) (c : C) (m : Mdl) : Mdl :=
  P (M.act c (s m))

/-- A section makes `P` surjective. -/
theorem surj_of_section (s : Mdl → X) (hsec : ∀ m, P (s m) = m) : Surj P :=
  fun m => ⟨s m, hsec m⟩

/-- **F1.** Exact descended dynamics exists iff `ker Π` is invariant; with a
section, no choice principle is needed (contrast `invariant_descends`). -/
theorem descends_iff_invariant_section (s : Mdl → X)
    (hsec : ∀ m, P (s m) = m) :
    Descends M P ↔ Invariant M (kerF P) := by
  constructor
  · exact descends_invariant M
  · intro hinv
    refine ⟨Tbar M P s, fun c x => ?_⟩
    exact hinv c (s (P x)) x (hsec (P x))

/-- **F1 (realization).** Under invariance, `T̄` itself realizes descent. -/
theorem tbar_realizes (s : Mdl → X) (hsec : ∀ m, P (s m) = m)
    (hinv : Invariant M (kerF P)) :
    ∀ c x, Tbar M P s c (P x) = P (M.act c x) :=
  fun c x => hinv c (s (P x)) x (hsec (P x))

/-- **F3 (unit).** `T̄` at the identity context is the identity — no
hypotheses beyond the section law. -/
theorem tbar_one (s : Mdl → X) (hsec : ∀ m, P (s m) = m) (m : Mdl) :
    Tbar M P s M.one m = m := by
  show P (M.act M.one (s m)) = m
  rw [M.act_one, hsec]

/-- **F3 (semigroup law under exact descent).** -/
theorem tbar_mul (s : Mdl → X) (hsec : ∀ m, P (s m) = m)
    (hinv : Invariant M (kerF P)) (c d : C) (m : Mdl) :
    Tbar M P s (M.mul c d) m = Tbar M P s c (Tbar M P s d m) := by
  show P (M.act (M.mul c d) (s m)) = P (M.act c (s (P (M.act d (s m)))))
  rw [M.act_mul]
  exact (hinv c (s (P (M.act d (s m)))) (M.act d (s m))
    (hsec (P (M.act d (s m))))).symm

/-- **F3 (uniqueness).** Any commuting reduced family equals `T̄`: the
section-built candidate is THE descended dynamics whenever one exists. -/
theorem tbar_unique (s : Mdl → X) (hsec : ∀ m, P (s m) = m)
    (T : C → Mdl → Mdl) (hT : ∀ c x, T c (P x) = P (M.act c x)) :
    ∀ c m, T c m = Tbar M P s c m := by
  intro c m
  calc T c m = T c (P (s m)) := by rw [hsec]
    _ = P (M.act c (s m)) := hT c (s m)

/-- **F2.** A returning pair (`Π x = Π y` but `Π (c • x) ≠ Π (c • y)`)
refutes exact descent and certifies BEHAVIORALLY relevant discarded
information — relative to the declared `C` and `Π`, nothing more. A causal
reading additionally requires the contexts to be typed as interventions via
a separately declared causal-action adapter; none is declared here. -/
theorem witness_refutes_descent (w : RPWitness M P) : ¬ Descends M P := by
  intro hd
  match hd with
  | ⟨T, hT⟩ => exact witness_no_reduced M w T hT

/-- **F4.** Nonzero reduced semigroup defect on the section-built candidate
refutes exact descent. -/
theorem defect_refutes_descent (s : Mdl → X) (hsec : ∀ m, P (s m) = m)
    (hdef : ∃ (c d : C) (m : Mdl),
      Tbar M P s (M.mul c d) m ≠ Tbar M P s c (Tbar M P s d m)) :
    ¬ Descends M P := by
  intro hd
  match hdef with
  | ⟨c, d, m, hne⟩ =>
    exact hne (tbar_mul M P s hsec (descends_invariant M hd) c d m)

end Retraction

/-! ## The ℕ-iteration action (single-generator free monoid) -/

/-- Iterate a step map (`iterate f n` applies `f` exactly `n` times). -/
def iterate (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iterate f n (f x)

theorem iterate_add (f : X → X) :
    ∀ (m n : Nat) (x : X), iterate f (m + n) x = iterate f m (iterate f n x)
  | _, 0, _ => rfl
  | m, n + 1, x => by
    show iterate f (m + n + 1) x = iterate f m (iterate f n (f x))
    show iterate f (m + n) (f x) = iterate f m (iterate f n (f x))
    exact iterate_add f m n (f x)

/-- `(ℕ, +, 0)` acting by iteration of a step map. -/
def natAct (f : X → X) : MAction Nat X where
  one := 0
  mul := (· + ·)
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc
  act := iterate f
  act_one := fun _ => rfl
  act_mul := fun c d x => iterate_add f c d x

/-! ## F5 — zero section defect WITHOUT exact descent (`Clamp3`) -/

namespace Clamp3

/-- The 3-state clamp chain `2 ↦ 1 ↦ 0 ↦ 0`. -/
def step : Fin 3 → Fin 3 :=
  fun i => ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Projection collapsing `{1, 2}`. -/
def proj : Fin 3 → Bool :=
  fun i => decide (i.val = 0)

/-- Selected section: `true ↦ 0`, `false ↦ 1`. -/
def sec : Bool → Fin 3 :=
  fun b => if b then 0 else 1

theorem sec_section : ∀ m, proj (sec m) = m := by decide

theorem iterate_zero_fix : ∀ n, iterate step n 0 = 0
  | 0 => rfl
  | n + 1 => iterate_zero_fix n

theorem iterate_one : ∀ n, iterate step (n + 1) 1 = 0
  | 0 => rfl
  | n + 1 => iterate_one n

/-- Closed form on the retained branch: the absorbing state never leaves. -/
theorem tbar_true (n : Nat) :
    Tbar (natAct step) proj sec n true = true := by
  show proj (iterate step n 0) = true
  rw [iterate_zero_fix n]
  decide

/-- Closed form on the merged branch, zero steps. -/
theorem tbar_false_zero :
    Tbar (natAct step) proj sec 0 false = false := by decide

/-- Closed form on the merged branch, at least one step. -/
theorem tbar_false_succ (k : Nat) :
    Tbar (natAct step) proj sec (k + 1) false = true := by
  show proj (iterate step (k + 1) 1) = true
  rw [iterate_one k]
  decide

/-- **F5 (defect vanishes on the section, everywhere).** -/
theorem zero_defect : ∀ (c d : Nat) (m : Bool),
    Tbar (natAct step) proj sec ((natAct step).mul c d) m =
      Tbar (natAct step) proj sec c (Tbar (natAct step) proj sec d m) := by
  intro c d m
  cases m with
  | true => rw [tbar_true, tbar_true, tbar_true]
  | false =>
    cases d with
    | zero =>
      rw [tbar_false_zero]
      show Tbar (natAct step) proj sec (c + 0) false =
        Tbar (natAct step) proj sec c false
      rw [Nat.add_zero]
    | succ k =>
      rw [tbar_false_succ k, tbar_true c]
      exact tbar_false_succ (c + k)

/-- **F5 (yet the kernel is NOT invariant).** Witness: states 1, 2 merge
under `proj` but their one-step images separate. -/
theorem not_invariant : ¬ Invariant (natAct step) (kerF proj) := by
  intro hinv
  have h12 : kerF proj (1 : Fin 3) 2 := by decide
  have := hinv 1 1 2 h12
  revert this
  show ¬ kerF proj (iterate step 1 1) (iterate step 1 2)
  decide

/-- The same failure as a native returning witness. -/
def witness : RPWitness (natAct step) proj where
  x := 1
  y := 2
  c := 1
  base_eq := by decide
  ret_ne := by decide

/-- **F5 (conclusion).** Zero semigroup defect on the selected section
coexists with failure of exact descent: the converse of F4 is FALSE without
additional fiber hypotheses. -/
theorem no_descent : ¬ Descends (natAct step) proj :=
  fun hd => not_invariant (descends_invariant (natAct step) hd)

end Clamp3

/-! ## F6 — fiber motion without returning obstruction (`FiberFlip`) -/

namespace FiberFlip

/-- Flip the hidden fiber coordinate, keep the projected coordinate. -/
def step : Bool × Bool → Bool × Bool :=
  fun p => (p.1, !p.2)

/-- Project to the first (retained) coordinate. -/
def proj : Bool × Bool → Bool :=
  fun p => p.1

theorem iterate_fst : ∀ (n : Nat) (p : Bool × Bool),
    (iterate step n p).1 = p.1
  | 0, _ => rfl
  | n + 1, p => iterate_fst n (step p)

/-- **F6 (motion).** The full state genuinely moves: nonzero "leakage" into
the fiber (the discrete analog of a nonzero instantaneous normal residual). -/
theorem motion : iterate step 1 (false, false) ≠ (false, false) := by decide

/-- **F6 (invariance).** Yet the kernel of the projection is invariant. -/
theorem invariant : Invariant (natAct step) (kerF proj) := by
  intro c x y h
  show (iterate step c x).1 = (iterate step c y).1
  rw [iterate_fst, iterate_fst]
  exact h

/-- **F6 (exact descent).** The projected dynamics is exactly the identity. -/
theorem descends : Descends (natAct step) proj :=
  ⟨fun _ b => b, fun c x => (iterate_fst c x).symm⟩

/-- **F6 (no witness).** No returning obstruction exists: fiber motion is
NOT behaviorally relevant discarded information relative to `proj`. -/
theorem no_witness (w : RPWitness (natAct step) proj) : False :=
  invariant_no_witness (natAct step) invariant w

end FiberFlip

end PCC
