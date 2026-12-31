import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open AnabelianReciprocityLaw

def LayersAreDual (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] (X : Extension K) (Y : X.Level) (O : OpenSubgroup X.Δ),
    IsProSurfaceGroup p g X.Δ → X.cuspGroups = ∅ → (∀ x : X.Δ, (x : X.E) ∈ Y.R ↔ x ∈ O) →
    ∃ V : Y.Layer p, ∀ (H : Submodule ℂ_[p] (O → ℂ_[p])) (r : Y.R) (η : Module.End ℂ_[p] H),
      (∀ l, l ∈ H ↔ Continuous l ∧ ∀ x y, l (x * y) = l x + l y) →
      (∀ (l : H) (x y : O), y.1.1 = r * x.1.1 * (r : X.E)⁻¹ → (η l).1 y = l.1 x) →
      LinearMap.trace _ _ η = (matrixOver V.ρ ℂ_[p] (Y.proj r)⁻¹).trace

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
