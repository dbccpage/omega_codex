/-!
# Aleph.«1.2.0.0.46.SummarySufficiency»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/SummarySufficiency.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.46.SummarySufficiency` is a filing address.
-/

/-!
# Summary sufficiency across updates and phase-erasing counterexample (Milestone 10.3)

Core-only Lean 4.33 module (zero imports; exact integers, zero floats; axioms within
`propext` and `Quot.sound`).

Layer: formal distinction and operational specification of a summary-descent audit for a reasoning
or state-tracking engine.

Setting. An engine compresses a state `x : X` to a summary `s x : S`, evolves `x` by `step : X → X`,
and emits a downstream verdict `v (step x) : V`. Replacing `x` by `s x` is sound when some map
`stepV : S → V` satisfies `stepV (s x) = v (step x)` for every `x` in the declared carrier.

Main results:
1. **Exact constructive descent criterion**:
   * On any enumerated carrier `xs : List X` with `[DecidableEq S]`, a summary predictor
     `stepV : S → V` matching `v ∘ step` on `xs` exists iff `v ∘ step` is constant on the `s`-fibres
     of `xs` (`summary_descent_iff_fibre_constant`, built by list lookup with zero `Classical.choice`).
   * Boolean audit check `checkSummarySufficient` decides fibre constancy when `V` also has
     `DecidableEq` (`checkSummarySufficient_iff`).
2. **Multi-step dynamical sufficiency**:
   * If `s` commutes with `step` (`∀ x y, s x = s y → s (step x) = s (step y)`), then equal
     summaries keep equal summaries after any `k` steps (`summaryClosed_iter`) and remain sufficient
     for every readout `r ∘ s` (`summaryClosed_readout_iter`).
3. **Hadamard phase-erasing counterexample**:
   * On two-sector Gaussian-integer states `(a, b) ∈ (Int × Int) × (Int × Int)`, the sector
     magnitude summary `(a₁² + a₂², b₁² + b₂²)` identifies `(1, 0), (1, 0)` with `(1, 0), (-1, 0)`,
     yet after one `H_2` step `(a + b, a - b)` their downstream sector energies `(4, 0)` vs `(0, 4)`
     disagree (`hadamard_magnitude_summary_insufficient`). Retaining the full signed pair restores
     sufficiency (`signed_summary_sufficient`).
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.SummarySufficiency

def iterStep {X : Type} (step : X → X) : Nat → X → X
  | 0, x => x
  | k + 1, x => step (iterStep step k x)

def FibreConstantOn {X S V : Type} (xs : List X) (s : X → S) (f : X → V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, s x = s y → f x = f y

def lookupSummary {X S V : Type} [DecidableEq S] (xs : List X) (s : X → S) (f : X → V)
    (dflt : V) (q : S) : V :=
  match xs.find? (fun w => decide (s w = q)) with
  | some w => f w
  | none => dflt

theorem find_some_mem_and_pred {X : Type} (xs : List X) (p : X → Bool) (w : X)
    (h : xs.find? p = some w) : w ∈ xs ∧ p w = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    unfold List.find? at h
    cases hp : p x with
    | true =>
      rw [hp] at h
      injection h with hxw
      subst hxw
      exact ⟨List.Mem.head rest, hp⟩
    | false =>
      rw [hp] at h
      obtain ⟨hm, hpw⟩ := ih h
      exact ⟨List.Mem.tail x hm, hpw⟩

theorem find_some_of_mem {X : Type} (xs : List X) (p : X → Bool) (x : X)
    (hx : x ∈ xs) (hpx : p x = true) : ∃ w, xs.find? p = some w := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    unfold List.find?
    cases hpy : p y with
    | true => exact ⟨y, rfl⟩
    | false =>
      cases hx with
      | head => rw [hpx] at hpy; cases hpy
      | tail _ hxm => exact ih hxm

/-- Constructive descent equivalence on a finite carrier `xs` (zero `Classical.choice`). -/
theorem summary_descent_iff_fibre_constant {X S V : Type} [DecidableEq S]
    (xs : List X) (dflt : V) (s : X → S) (step : X → X) (v : X → V) :
    (∃ stepV : S → V, ∀ x ∈ xs, stepV (s x) = v (step x)) ↔
      FibreConstantOn xs s (fun x => v (step x)) := by
  constructor
  · rintro ⟨stepV, hV⟩ x hx y hy hxy
    dsimp only
    rw [← hV x hx, ← hV y hy, hxy]
  · intro hfc
    refine ⟨lookupSummary xs s (fun x => v (step x)) dflt, ?_⟩
    intro x hx
    unfold lookupSummary
    obtain ⟨w, hw⟩ := find_some_of_mem xs (fun z => decide (s z = s x)) x hx (decide_eq_true rfl)
    rw [hw]
    obtain ⟨hw_mem, hsw⟩ := find_some_mem_and_pred xs _ w hw
    exact hfc w hw_mem x hx (of_decide_eq_true hsw)

def checkSummarySufficient {X S V : Type} [DecidableEq S] [DecidableEq V]
    (xs : List X) (s : X → S) (step : X → X) (v : X → V) : Bool :=
  xs.all (fun x => xs.all (fun y => !(decide (s x = s y)) || decide (v (step x) = v (step y))))

theorem checkSummarySufficient_iff {X S V : Type} [DecidableEq S] [DecidableEq V]
    (xs : List X) (s : X → S) (step : X → X) (v : X → V) :
    checkSummarySufficient xs s step v = true ↔
      FibreConstantOn xs s (fun x => v (step x)) := by
  unfold checkSummarySufficient FibreConstantOn
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h x hx y hy hs
    rcases h x hx y hy with hne | heq
    · exact absurd hs hne
    · exact heq
  · intro h x hx y hy
    by_cases hs : s x = s y
    · exact Or.inr (h x hx y hy hs)
    · exact Or.inl hs

/-! ## Multi-step summary closure -/

theorem summaryClosed_iter {X S : Type} (s : X → S) (step : X → X)
    (hclosed : ∀ x y, s x = s y → s (step x) = s (step y)) :
    ∀ (k : Nat) (x y : X), s x = s y → s (iterStep step k x) = s (iterStep step k y)
  | 0, _, _, h => h
  | k + 1, x, y, h => hclosed _ _ (summaryClosed_iter s step hclosed k x y h)

theorem summaryClosed_readout_iter {X S V : Type} (s : X → S) (step : X → X) (r : S → V)
    (hclosed : ∀ x y, s x = s y → s (step x) = s (step y))
    (k : Nat) (x y : X) (h : s x = s y) :
    r (s (iterStep step k x)) = r (s (iterStep step k y)) :=
  congrArg r (summaryClosed_iter s step hclosed k x y h)

/-! ## Hadamard phase-erasing counterexample on `ℤ[i]²` -/

abbrev GI := Int × Int
abbrev State2 := GI × GI

def gnormSq (z : GI) : Int := z.1 * z.1 + z.2 * z.2
def magSummary (st : State2) : Int × Int := (gnormSq st.1, gnormSq st.2)
def h2Step (st : State2) : State2 := ((st.1.1 + st.2.1, st.1.2 + st.2.2), (st.1.1 - st.2.1, st.1.2 - st.2.2))
def firstSectorEnergy (st : State2) : Int := gnormSq st.1

def twoInputs : List State2 := [((1, 0), (1, 0)), ((1, 0), (-1, 0))]

theorem hadamard_magnitude_summary_insufficient :
    magSummary ((1, 0), (1, 0)) = magSummary ((1, 0), (-1, 0)) ∧
    firstSectorEnergy (h2Step ((1, 0), (1, 0))) = 4 ∧
    firstSectorEnergy (h2Step ((1, 0), (-1, 0))) = 0 ∧
    checkSummarySufficient twoInputs magSummary h2Step firstSectorEnergy = false ∧
    ¬ ∃ stepV : (Int × Int) → Int,
      ∀ x ∈ twoInputs, stepV (magSummary x) = firstSectorEnergy (h2Step x) := by
  refine ⟨rfl, rfl, rfl, by decide, ?_⟩
  intro hex
  have hfc := (summary_descent_iff_fibre_constant twoInputs 0 magSummary h2Step firstSectorEnergy).mp hex
  have hchk := (checkSummarySufficient_iff twoInputs magSummary h2Step firstSectorEnergy).mpr hfc
  have hfalse : checkSummarySufficient twoInputs magSummary h2Step firstSectorEnergy = false := by decide
  rw [hfalse] at hchk
  cases hchk

theorem signed_summary_sufficient :
    checkSummarySufficient twoInputs (fun x => x) h2Step firstSectorEnergy = true := by
  decide

end OmegaCodex.Reasoning.SummarySufficiency
