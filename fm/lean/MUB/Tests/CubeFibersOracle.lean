import MUB.CubeFibers

open MUB.CubeFibers

/-- Print the six ordered counts, then the two moments in the module's basis. -/
def main : IO Unit := do
  for a in [0:7] do
    for b in [0:7 - a] do
      for c in [0:7 - a - b] do
        for d in [0:7 - a - b - c] do
          for e in [0:7 - a - b - c - d] do
            let f := 6 - a - b - c - d - e
            let counts : Counts := ⟨a, b, c, d, e, f⟩
            let first := firstMoment counts
            let second := secondMoment counts
            IO.println s!"{a} {b} {c} {d} {e} {f}\t{first.1} {first.2}\t{second.1} {second.2}"
