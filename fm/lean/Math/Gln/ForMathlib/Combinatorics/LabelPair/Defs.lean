module

public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace Science.CliqueDecomposition

abbrev LabelPair (q : ℕ) : Type := {e : Fin q × Fin q // e.1 < e.2}

end Science.CliqueDecomposition
