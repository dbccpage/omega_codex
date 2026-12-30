import Mathlib.Data.Finset.Insert

namespace Science.SimpleHomotopy

def verts {U : Type*} (K : Set (Finset U)) : Set U := {v | {v} ∈ K}

end Science.SimpleHomotopy
