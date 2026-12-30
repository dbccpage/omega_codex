import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def NumberFieldZariskiDensity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (f : MvPolynomial ((K →+* ℂ) × ι) ℂ),
    (∀ x : ι → K, MvPolynomial.eval (fun z => z.1 (x z.2)) f = 0) → f = 0

end ArtinAllFieldsProofs.P3_11
