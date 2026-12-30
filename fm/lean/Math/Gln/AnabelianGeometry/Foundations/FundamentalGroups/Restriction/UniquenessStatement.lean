import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionUniqueTrans

open B FrattiniFrame TowerRestriction

def RestrictionUnique : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ : Set (HPlace k L)), TowerRestrictionHypotheses k L A l → S₀ ⊆ S₁ →
    ∀ f f' : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, (∀ si, IsRes l si (f si)) →
      (∀ si, IsRes l si (f' si)) → f = f'

def RestrictionCompose : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ S₂ : Set (HPlace k L)), TowerRestrictionHypotheses k L A l → S₀ ⊆ S₁ → S₁ ⊆ S₂ →
    ∀ (si : towerGaloisGroup₂ k L A l S₂) (ta : towerGaloisGroup₂ k L A l S₁) (rh : towerGaloisGroup₂ k L A l S₀),
      IsRes l si ta → IsRes l ta rh → IsRes l si rh

end RestrictionUniqueTrans
end G
end PadicSections
