import WitnessedDifference.OmegaOneHandoff

open WitnessedDifference.OmegaOneHandoff

/-- Rows of the finite differential test for the independent JSON checker. -/
private def panelSheets : List Sheet := Id.run do
  let mut rows : Array Sheet := #[]
  for scope in [0, 1] do
    for frame in [[60, 62], [62, 60]] do
      for edge in [none, some (0, 1), some (1, 0), some (0, 0), some (1, 2)] do
        for roster in [none, some [], some [0, 1], some [1, 0, 1], some [0, 1, 2]] do
          rows := rows.push ⟨scope, frame, edge, roster⟩
  return rows.toList

def main : IO Unit := do
  for goal in [Claim.mark, Claim.edge, Claim.whole] do
    for l in panelSheets do
      let row := panelSheets.map (fun r => if accepts goal l r then '1' else '0')
      IO.println (String.ofList row)
