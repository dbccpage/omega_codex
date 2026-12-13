import AlephExternal.«0.4.5.0.15.FourteenthRename»

/-!
# AlephExternal.«0.4.5.0.6.FifteenthState»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/Archive/Tfqm/Imported/GenesisOngoing/Fifteenth/State.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 27930e22216cc2b6bda448c173d8b2261009b7b05ffdd348d505294598f3ca19 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisOngoing.Fifteenth.State
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-!
# Admission records, and the unchosen tagged reading

`prompt/fifteenth/seed_prompt.md` is the ninth seed with one passage added:
a result of the changes is reached; whether it is admitted is not given by
the reaching; record for every result whether it is admitted; reaching a
result does not make it admitted.

The state of the fifteenth seed under the chosen reading C-A1 is the ninth's
`NDSt`.  Admission is a record of a result (`Fifteenth/Step.lean`).  The
unchosen reading C-A2 tags a ninth state with an admission record (`Tagged`).
-/

namespace Seed.Fifteenth

open Seed Seed.Ninth Seed.Eighth

/-- Whether a result is admitted: neither `xry` nor `xsy`. -/
inductive Admission
  | notAdmitted
  | admitted
deriving DecidableEq, Repr

/-- Unchosen reading C-A2: a ninth state together with an admission record. -/
structure Tagged where
  state : NDSt
  admission : Admission

namespace Tagged

/-- The ninth's size: admission is not an assertion and is not counted. -/
def size (t : Tagged) : ℕ := t.state.size

/-- The empty beginning, not admitted (no reaching has admitted it). -/
def start : Tagged := ⟨empty9, .notAdmitted⟩

end Tagged

/-- Two terms with `0 r 1` and `0 s 1` each once. -/
def twoBoth : NDSt :=
  ⟨{0, 1}, fun _q p => if p = (0, 1) then 1 else 0⟩

theorem twoBoth_M_r : twoBoth.M false (0, 1) = 1 := by simp [twoBoth]
theorem twoBoth_M_s : twoBoth.M true (0, 1) = 1 := by simp [twoBoth]

theorem twoBoth_T : twoBoth.T = {0, 1} := rfl

end Seed.Fifteenth
