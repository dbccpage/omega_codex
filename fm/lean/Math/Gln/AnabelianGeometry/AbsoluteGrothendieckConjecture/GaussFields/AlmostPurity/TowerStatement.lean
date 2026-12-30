import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Classical

def almostDualIdentityTower : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (R : Subring N)
    (D S T : (N ≃ₐ[K] N) → Prop) (d d' : N), (∀ σ, D σ → T σ → S σ) →
    hasTraceIdentity (K := K) (R : Set N) D S d → hasTraceIdentity (K := K) (R : Set N) S T d' →
    hasTraceIdentity (K := K) (R : Set N) D T (d * d')

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
