import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def TotallyComplexExtension : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], NumberField.IsTotallyComplex E →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K], NumberField.IsTotallyComplex K

end ArtinAllFieldsProofs.Z.B
