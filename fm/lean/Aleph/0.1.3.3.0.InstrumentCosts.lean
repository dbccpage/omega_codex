import Aleph.«0.1.3.0.0.ExtensionMinimum»
import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.1.3.2.1.PricedObservation»

/-!
AuthorityEffect: None.

# Instrument prices as attained extension costs

A fixed suite returns the free report and the readings of the selected
instruments. A report-first strategy routes each input to a decision tree
using its free report and returns the readings along its measured path. The
prices and candidate classes come from `Aleph.«0.1.3.2.1.PricedObservation»`
(`OmegaCodex.PricedObservation`).
Fixed prices sum the selected instrument prices. Adaptive prices give the
worst path cost over the finite state set.

Note on feasibility semantics: `fixedTask.discharges` and
`adaptiveTask.discharges` require fiber constancy (`∀ x y, ¬ Obstruction.O result inst.question x y`),
not a total ambient decoder `Factors` (which can differ when `n = 0` and
`A = Empty`, cf. `0.0.0.0.4.empty_source_no_factors`).
-/

set_option autoImplicit false

namespace Aleph.InstrumentCosts

open ExtensionMinimum OmegaCodex.PricedObservation

variable {n k : Nat} {P A M : Type}
variable (inst : Instance n k P A M)

theorem unresolved_iff_obstruction (x y : Fin n) :
    Unresolved inst x y ↔ Obstruction.O inst.report inst.question x y := Iff.rfl

def fixedReport (suite : Suite k) (x : Fin n) : P × List M :=
  (inst.report x, suite.map fun i => inst.meas i x)

def fixedTask : Task (Suite k) (Fin n → P × List M) where
  applies suite result := result = fixedReport inst suite
  preserves result := ∀ x, (result x).1 = inst.report x
  discharges result := ∀ x y, ¬ Obstruction.O result inst.question x y

variable [DecidableEq A]

theorem fixed_feasible (suite : Suite k) :
    (fixedTask inst).Feasible suite ↔ Sufficient inst suite := by
  constructor
  · rintro ⟨_, rfl, _, discharged⟩ x y reported agree
    by_cases q : inst.question x = inst.question y
    · exact q
    · exact (discharged x y ⟨Prod.ext reported (List.map_inj_left.mpr agree), q⟩).elim
  · intro sufficient
    refine ⟨_, rfl, fun _ => rfl, ?_⟩
    intro x y obstruction
    have old := congrArg Prod.fst obstruction.1
    have instruments := List.map_inj_left.mp (congrArg Prod.snd obstruction.1)
    exact obstruction.2 (sufficient x y old instruments)

variable [DecidableEq P] [DecidableEq M]

theorem fixed_minimum_iff (v : Nat) :
    Nonempty (Attained (fixedTask inst) natCost (cost inst) v) ↔ fixedOpt inst = .fin v := by
  rw [attained_iff, fixedOpt_spec]
  simp only [fixed_feasible, natCost]

/-- Follow the instrument tree on a supplied state, retaining each measured value. -/
def readings : Tree k M → Fin n → List M
  | .leaf, _ => []
  | .ask i next, x => inst.meas i x :: readings (next (inst.meas i x)) x

theorem correct_iff_readings (t : Tree k M) (C : List (Fin n)) :
    Correct inst t C ↔
      ∀ x ∈ C, ∀ y ∈ C, readings inst t x = readings inst t y →
        inst.question x = inst.question y := by
  induction t generalizing C with
  | leaf =>
    exact ⟨fun h x hx y hy _ => h x hx y hy, fun h x hx y hy => h x hx y hy rfl⟩
  | ask i next ih =>
    constructor
    · intro correct x hx y hy same
      obtain ⟨first, rest⟩ := List.cons.inj same
      rw [← first] at rest
      exact (ih (inst.meas i x) _).mp (correct x hx)
        x ((mem_branch inst).mpr ⟨hx, rfl⟩) y ((mem_branch inst).mpr ⟨hy, first.symm⟩) rest
    · intro resolves x hx
      apply (ih (inst.meas i x) _).mpr
      intro y hy z hz tail
      obtain ⟨withinY, valueY⟩ := (mem_branch inst).mp hy
      obtain ⟨withinZ, valueZ⟩ := (mem_branch inst).mp hz
      apply resolves y withinY z withinZ
      simp only [readings, valueY, valueZ, tail]

def adaptiveReport (strategy : P → Tree k M) (x : Fin n) : P × List M :=
  (inst.report x, readings inst (strategy (inst.report x)) x)

def adaptiveTask : Task (P → Tree k M) (Fin n → P × List M) where
  applies strategy result := result = adaptiveReport inst strategy
  preserves result := ∀ x, (result x).1 = inst.report x
  discharges result := ∀ x y, ¬ Obstruction.O result inst.question x y

theorem adaptive_feasible (σ : P → Tree k M) :
    (adaptiveTask inst).Feasible σ ↔ ReportFirstCorrect inst σ := by
  constructor
  · rintro ⟨_, rfl, _, resolved⟩ anchor
    apply (correct_iff_readings inst _ _).mpr
    intro x hx y hy same
    have rx := (mem_fiber inst).mp hx
    have ry := (mem_fiber inst).mp hy
    by_cases q : inst.question x = inst.question y
    · exact q
    · apply False.elim (resolved x y ⟨Prod.ext (rx.trans ry.symm) ?_, q⟩)
      change readings inst (σ (inst.report x)) x = readings inst (σ (inst.report y)) y
      rwa [rx, ry]
  · intro correct
    refine ⟨_, rfl, fun _ => rfl, fun x y h => h.2 ?_⟩
    have report : inst.report x = inst.report y := congrArg Prod.fst h.1
    have trace : readings inst (σ (inst.report x)) x = readings inst (σ (inst.report y)) y :=
      congrArg Prod.snd h.1
    rw [← report] at trace
    exact (correct_iff_readings inst _ _).mp (correct x)
      x ((mem_fiber inst).mpr rfl) y ((mem_fiber inst).mpr report.symm) trace

theorem adaptive_minimum_iff (v : Nat) :
    Nonempty (Attained (adaptiveTask inst) natCost (strategyCost inst) v) ↔
      adaptiveOpt inst = .fin v := by
  rw [attained_iff, adaptiveOpt_spec]
  simp only [adaptive_feasible, natCost]

theorem all_instruments_blind (bad : ∃ x y, BadPair inst x y) :
    (fixedTask inst).Infeasible ∧ (adaptiveTask inst).Infeasible := by
  constructor
  · intro s hs
    exact (feasibility_iff inst).2.mp ⟨s, (fixed_feasible inst s).mp hs⟩ bad
  · intro σ hσ
    exact (strategy_exists_iff inst).mp ⟨σ, (adaptive_feasible inst σ).mp hσ⟩ bad

theorem four_state_prices :
    Nonempty (Attained (fixedTask Witness.fourState) natCost (cost Witness.fourState) 7) ∧
      Nonempty (Attained (adaptiveTask Witness.fourState) natCost
        (strategyCost Witness.fourState) 4) :=
  ⟨(fixed_minimum_iff _ _).mpr Witness.fourState_fixed,
    (adaptive_minimum_iff _ _).mpr Witness.fourState_adaptive⟩

#print axioms unresolved_iff_obstruction
#print axioms fixed_feasible
#print axioms fixed_minimum_iff
#print axioms correct_iff_readings
#print axioms adaptive_feasible
#print axioms adaptive_minimum_iff
#print axioms all_instruments_blind
#print axioms four_state_prices

end Aleph.InstrumentCosts
