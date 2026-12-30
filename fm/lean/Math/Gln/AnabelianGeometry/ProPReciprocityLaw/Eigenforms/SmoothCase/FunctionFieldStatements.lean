import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open AnabelianReciprocityLaw

def ModelOfNoNode (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p),
    IsWeil p g X → ¬HasNode X ι → ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Algebra K L),
      FiniteDimensional ℚ_[p] L ∧ (∀ x, ι (algebraMap K _ x) = algebraMap K L x) ∧ Nonempty (ProModel p X L)

def ModelIsUnique : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K) (M M' : ProModel p X K),
    p ≠ 2 → 2 ≤ g → IsProSurfaceGroup p g X.Δ → Nonempty (M.C.F ≃ₐ[K] M'.C.F)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
