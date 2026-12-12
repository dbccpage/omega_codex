import Computation.CanonicalStartWord

/-!
# Finite evaluation of represented machine words

A supplied transition function acts on the existing list-tape configurations.
After the specified number of steps, the evaluator returns a word only if
its current configuration has no transition. The tape alphabet supplies its
blank. The step budget counts transitions, including zero for a halted start.
-/

namespace Aleph.BoundedMachine

open OmegaCodex.Computation
open TuringRewriting Rewriting CanonicalStartWord KleeneDeciders

universe u v
variable {Γ : Type u} {Λ : Type v} [Inhabited Γ]

/-- Execute up to the supplied number of transitions, retaining a halted
configuration for all remaining steps. -/
def run (m : Machine Γ Λ) (c : Cfg Γ Λ) : Nat → Cfg Γ Λ
  | 0 => c
  | fuel + 1 =>
    let previous := run m c fuel
    (step m previous).getD previous

/-- A successful result records the actual word of the terminal configuration. -/
def normalAt (m : Machine Γ Λ) (c : Cfg Γ Λ) (fuel : Nat) : Option (List (Sym Γ Λ)) :=
  let terminal := run m c fuel
  match step m terminal with
  | none => some (cfgWord terminal)
  | some _ => none

theorem run_reaches (m : Machine Γ Λ) (c : Cfg Γ Λ) (fuel : Nat) :
    Reaches m c (run m c fuel) := by
  induction fuel with
  | zero => exact .refl c
  | succ fuel ih =>
    cases hs : step m (run m c fuel) with
    | none => simpa [run, hs] using ih
    | some next => simpa [run, hs] using Reaches.tail ih hs

private theorem fuel_of_reaches {m : Machine Γ Λ} {c d : Cfg Γ Λ} (h : Reaches m c d) :
    ∃ fuel, run m c fuel = d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, by simp [run, hn, hs]⟩

private theorem reaches_word {m : Machine Γ Λ} {c d : Cfg Γ Λ} (h : Reaches m c d) :
    Reach (Rules m) (cfgWord c) (cfgWord d) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (word_step_fwd hs)

theorem normalAt_exact (m : Machine Γ Λ) (c : Cfg Γ Λ) (fuel : Nat) (w : List (Sym Γ Λ)) :
    normalAt m c fuel = some w ↔ step m (run m c fuel) = none ∧ cfgWord (run m c fuel) = w := by
  cases hs : step m (run m c fuel) <;> simp [normalAt, hs]

/-- The checked word is both reachable from this concrete start and irreducible. -/
theorem normalAt_sound {m : Machine Γ Λ} {c : Cfg Γ Λ} {fuel : Nat} {w : List (Sym Γ Λ)}
    (h : normalAt m c fuel = some w) : Reach (Rules m) (cfgWord c) w ∧ Irreducible (Rules m) w := by
  obtain ⟨hs, rfl⟩ := (normalAt_exact m c fuel w).mp h
  exact ⟨reaches_word (run_reaches m c fuel), (irreducible_iff_halted (rep_exists _)).mpr hs⟩

/-- Some finite step budget succeeds exactly when the supplied machine halts. -/
theorem normalAt_exists_iff (m : Machine Γ Λ) (c : Cfg Γ Λ) :
    (∃ fuel w, normalAt m c fuel = some w) ↔ Halts m c := by
  constructor
  · rintro ⟨n,w,h⟩
    exact ⟨run m c n, run_reaches m c n, ((normalAt_exact m c n w).mp h).1⟩
  · rintro ⟨d, reaches, halt⟩
    obtain ⟨n, hn⟩ := fuel_of_reaches reaches
    exact ⟨n, cfgWord d, (normalAt_exact m c n _).mpr (by simp [hn, halt])⟩

/-- A result that has been returned remains the same at every larger budget. -/
theorem normalAt_stable {m : Machine Γ Λ} {c : Cfg Γ Λ} {fuel : Nat} {w : List (Sym Γ Λ)}
    (h : normalAt m c fuel = some w) (extra : Nat) : normalAt m c (fuel + extra) = some w := by
  obtain ⟨hs, hw⟩ := (normalAt_exact m c fuel w).mp h
  have stopped : ∀ n, run m c (fuel + n) = run m c fuel := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [run, ih, hs]
  exact (normalAt_exact m c _ w).mpr (by rw [stopped]; exact ⟨hs, hw⟩)

/-- Instantiate on canonical words of encoded programs and inputs. The fixed
machine must already satisfy the interpreter correspondence for every supplied
program and input. -/
theorem interpreter_accepts_iff (m : Machine Γ Λ) (entry : Λ) (bottom bitZero bitOne : Γ)
    (machineLaw : ∀ e n, (∃ v, Eval e n v) ↔
      Halts m (canonical entry bottom bitZero bitOne (pair (encode e) n))) (e : Code) (n : Nat) :
    (∃ fuel w, normalAt m (canonical entry bottom bitZero bitOne (pair (encode e) n)) fuel = some w) ↔
      ∃ v, Eval e n v :=
  (normalAt_exists_iff m _).trans (machineLaw e n).symm

/-- A proposed finite cutoff for self-inputs cannot recognize every terminating
program if its yes/no classifier belongs to the existing Kleene class. Both
the interpreter law and the classifier's membership are explicit premises. -/
theorem no_computable_cutoff (m : Machine Γ Λ) (entry : Λ) (bottom bitZero bitOne : Γ)
    (machineLaw : ∀ e n, (∃ v, Eval e n v) ↔
      Halts m (canonical entry bottom bitZero bitOne (pair (encode e) n)))
    (budget : Code → Nat) :
    let accepts := fun e => (normalAt m (canonical entry bottom bitZero bitOne
      (pair (encode e) (encode e))) (budget e)).isSome
    Computes encode accepts → ¬ ∀ e, (∃ v, Eval e (encode e) v) → accepts e = true := by
  intro accepts computable covers
  apply self_halting_not_computable
  refine ⟨accepts, computable, fun e => ⟨?_, covers e⟩⟩
  intro accepted
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp accepted
  exact (interpreter_accepts_iff m entry bottom bitZero bitOne machineLaw e (encode e)).mp
    ⟨budget e, w, hw⟩

/-- The native right-moving runner reaches a new position at every transition. -/
theorem runner_exhausts (c : Cfg Bool Unit) (fuel : Nat) : normalAt runner c fuel = none := by
  cases h : normalAt runner c fuel with
  | none => rfl
  | some w => exact False.elim (runner_never_halts c ((normalAt_exists_iff runner c).mp ⟨fuel,w,h⟩))

/-- A live initial configuration can exhaust fuel and halt at the next budget. -/
theorem writeOne_boundary :
    normalAt writeOne ⟨false,false,[],[]⟩ 0 = none ∧
      normalAt writeOne ⟨false,false,[],[]⟩ 1 = some (cfgWord ⟨true,true,[],[]⟩) := ⟨rfl,rfl⟩

#print axioms run_reaches
#print axioms normalAt_exact
#print axioms normalAt_sound
#print axioms normalAt_exists_iff
#print axioms normalAt_stable
#print axioms interpreter_accepts_iff
#print axioms no_computable_cutoff
#print axioms runner_exhausts
#print axioms writeOne_boundary

end Aleph.BoundedMachine
