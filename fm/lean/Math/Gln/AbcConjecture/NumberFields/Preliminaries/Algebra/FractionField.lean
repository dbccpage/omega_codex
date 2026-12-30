module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace AbcNumberFields.Preliminaries₃



def FractionField (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (FractionField A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (FractionField A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (FractionField A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev FractionField.algebraOfAlgebra : Algebra k (FractionField A) :=
  ((algebraMap A (FractionField A)).comp (algebraMap k A)).toAlgebra

end AbcNumberFields.Preliminaries₃
