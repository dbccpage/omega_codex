import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.LocalConditions.OrdinaryDefs

set_option autoImplicit false

open scoped NumberField Matrix Pointwise
open NumberField DworkFamily.St
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top


def PlaceUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (τ : K →+* Ql p) (v w : RamanujanSelberg.Pl K),
    (∃ τ' : (lf v).K →+* Ql p, Continuous τ' ∧ τ'.comp (algebraMap K (lf v).K) = τ) →
    (∃ τ' : (lf w).K →+* Ql p, Continuous τ' ∧ τ'.comp (algebraMap K (lf w).K) = τ) → v = w

end ArtinAllFieldsProofs.Top
