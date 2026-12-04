import AtpuC5Circuit

def main : IO Unit := do
  for h in [:32] do
    for u in [:16] do
      IO.println s!"{h}\t{u}\t{AtpuC5Circuit.pack (AtpuC5Circuit.bits (AtpuC5Circuit.network (AtpuC5Circuit.edgeWord h) (AtpuC5Circuit.labelWord u)))}"
