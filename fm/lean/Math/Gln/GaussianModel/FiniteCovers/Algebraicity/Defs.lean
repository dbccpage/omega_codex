import Gln.GaussianModel.FiniteCovers.AmbientClosure

namespace FiniteCoverTheory
open GaussianFoundations

def Stage.Existence {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) : Prop :=
  ∀ (H : OpenSubgroup Z) (z : Z), S.T.galois z = 1 → z ∈ H

class FiniteCovers : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) : S.Existence

end FiniteCoverTheory
