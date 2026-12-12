import AlephExternal.«0.4.5.0.66.TwelfthCompare»

/-!
# AlephExternal.«0.4.5.0.67.TwelfthRename»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/Archive/Tfqm/Imported/GenesisOngoing/Twelfth/Rename.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: fe2348a5f3140745650c1067000dc2709a99e82dfc129501d803d86d0eacc415 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisOngoing.Twelfth.Rename
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-!
# Exchange of the relations carries identification records

Plan target 4.  The terms are unchanged by the exchange (`swap9_T`), so the
2×2 block of one relation on `s` is the 2×2 block of the other relation on
`s.swap`.
-/

namespace Seed.Twelfth

open Seed Seed.Ninth Seed.Eighth NDSt

theorem recordRel_swap (s : NDSt) (q : Rel) (u v : ℕ) :
    recordRel s.swap q u v = recordRel s (!q) u v := by
  unfold recordRel NDSt.swap
  rfl

theorem recordOf_swap (s : NDSt) (u v : ℕ) :
    recordOf s.swap u v = ⟨(recordOf s u v).s, (recordOf s u v).r⟩ := by
  simp [recordOf, recordRel_swap]

theorem Step12.swap {s t : NDSt} (h : Step12 s t) : Step12 s.swap t.swap :=
  Step9.swap h

end Seed.Twelfth
