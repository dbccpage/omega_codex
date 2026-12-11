import AlephExternal.«0.4.5.0.63.ThirteenthRename»

/-!
# AlephExternal.«0.4.5.0.16.FourteenthState»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/Archive/Tfqm/Imported/GenesisOngoing/Fourteenth/State.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: e68765c063163a6b9f46d89f2871a79a86103baec2f45fdc925c58704ddc4995 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisOngoing.Fourteenth.State
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-!
# Leftover writings, and the unchosen tagged reading

`prompt/fourteenth/seed_prompt.md` is the ninth seed with one passage added:
after every change, record what that change leaves.  A leftover is written
neither `xry` nor `xsy`.  A leftover is not an assertion and is not an answer.

The state of the fourteenth seed under the chosen reading C-F1 is the ninth's
`NDSt`.  Leftover is a writing of the change (`Fourteenth/Step.lean`).  The
unchosen reading C-F2 tags a ninth state with a leftover writing (`Tagged`).
-/

namespace Seed.Fourteenth

open Seed Seed.Ninth Seed.Eighth Seed.Tenth

/-- A leftover writing: neither `xry` nor `xsy`. -/
inductive LeftWriting
  | nothing
  | pair (x y : ℕ)
  | merge (u v : ℕ)
deriving DecidableEq, Repr

/-- Unchosen reading C-F2: a ninth state together with leftover writing. -/
structure Tagged where
  state : NDSt
  leftover : LeftWriting

namespace Tagged

/-- The ninth's size: leftover is not an assertion and is not counted. -/
def size (t : Tagged) : ℕ := t.state.size

/-- The empty beginning, tagged nothing (no incoming change). -/
def start : Tagged := ⟨empty9, .nothing⟩

end Tagged

/-- Two terms with `0 r 1` and `0 s 1` each once. -/
def twoBoth : NDSt :=
  ⟨{0, 1}, fun _q p => if p = (0, 1) then 1 else 0⟩

theorem twoBoth_M_r : twoBoth.M false (0, 1) = 1 := by simp [twoBoth]
theorem twoBoth_M_s : twoBoth.M true (0, 1) = 1 := by simp [twoBoth]

theorem twoBoth_T : twoBoth.T = {0, 1} := rfl

end Seed.Fourteenth
