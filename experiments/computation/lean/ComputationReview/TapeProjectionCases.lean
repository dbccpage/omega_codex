import Computation.CleanProjection

open OmegaCodex.Computation
open PolyTimeClasses BinaryTMClock CleanProjection TMProjection TMSequencing TuringRewriting

private def looseCount (w : Word) :=
  (clock fstMachine (3*w.length+1) (initial 0 w)).map (fun (z,k) => (output z,k))

private def cleanCount (w : Word) :=
  (clock project (budget w.length) (ready 0 w 1 4)).map (fun (z,k) => (output z,k))

#guard (looseCount [true]).map Prod.fst == some []
#guard (cleanCount [true]).map Prod.fst == some [true]
#guard dec [false,true] == dec (tpair [] [])
#guard [false,true] != tpair [] []
#guard dec (tpair [true,false] [false,true]) == ([true,false],[false,true])
#guard (looseCount (tpair [true,false] [false,true])).map Prod.fst == some [true,false]
#guard (cleanCount (tpair [true,false] [false,true])).map Prod.fst == some [true,false]
#eval (looseCount [true], cleanCount [true])

-- Both words have the same decoded pair, while the clean table distinguishes them.
theorem clean_output_does_not_factor_through_dec :
    ¬ ∃ f : Word × Word → Option Word, ∀ w, (cleanCount w).map Prod.fst = f (dec w) := by
  rintro ⟨f, reads⟩
  have collision : dec [true] = dec (tpair [] []) := rfl
  have eq := (reads [true]).trans ((congrArg f collision).trans (reads (tpair [] [])).symm)
  have left : (cleanCount [true]).map Prod.fst = some [true] := by decide
  have right : (cleanCount (tpair [] [])).map Prod.fst = some [] := by decide
  rw [left, right] at eq
  cases eq

#print axioms clean_output_does_not_factor_through_dec
