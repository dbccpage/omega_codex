import AlephExternal.«0.4.5.0.4.FifteenthCompare»

/-!
# AlephExternal.«0.4.5.0.5.FifteenthRename»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/Archive/Tfqm/Imported/GenesisOngoing/Fifteenth/Rename.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 7d6c6646f01b252e9232280bdc716bb0281f53f22d54cd3c0841ac37dbc039d8 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisOngoing.Fifteenth.Rename
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-!
# Exchange of the relations keeps the admission record

Plan target 4.  Admission names no relation, so exchanging the relations
keeps the record.  A change of the four kinds still leaves not-admitted.
-/

namespace Seed.Fifteenth

open Seed Seed.Ninth Seed.Eighth NDSt

theorem admission_swap : reaching = reaching := rfl

theorem admission_swap_admitted : admitted = admitted := rfl

theorem Step15.swap {s t : NDSt} (h : Step15 s t) : Step15 s.swap t.swap :=
  Step9.swap h

end Seed.Fifteenth
