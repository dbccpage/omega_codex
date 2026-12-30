
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut tally : Std.HashMap String Nat := {}
  for (n, c) in env.constants.map₂.toList do
    if c matches .thmInfo _ then
      if !n.isInternalDetail then
        let ax ← liftCoreM (collectAxioms n)
        total := total + 1
        let key := toString (ax.qsort Name.lt).toList
        tally := tally.insert key (tally.getD key 0 + 1)
  logInfo m!"CENSUS theorems={total}"
  for (k, v) in tally.toList do
    logInfo m!"CENSUS {v} {k}"
