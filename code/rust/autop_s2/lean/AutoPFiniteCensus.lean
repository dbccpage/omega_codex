import AutoPFinite.Wire

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    output.putStrLn (AutoPFinite.Wire.line s).compress
