module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.TotalSpace
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs
public import Gln.AbcConjecture.NumberFields.Preliminaries.Algebra.DerivationFraction
public import Gln.AbcConjecture.NumberFields.Preliminaries.Algebra.FractionField
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

abbrev TotalField (g : ℕ) : Type := FractionField (TotalRing g)

instance : Algebra ℂ (TotalField g) := FractionField.algebraOfAlgebra ℂ (TotalRing g)

instance : IsScalarTower ℂ (TotalRing g) (TotalField g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (TotalField g) := charZero_of_injective_algebraMap (algebraMap ℂ (TotalField g)).injective

def baseElement (g : ℕ) : BaseRing g →ₐ[ℂ] TotalField g :=
  (IsScalarTower.toAlgHom ℂ (TotalRing g) (TotalField g)).comp (baseToTotal g)

theorem baseElement_injective : Function.Injective (baseElement g) :=
  (IsFractionRing.injective (TotalRing g) (TotalField g)).comp baseToTotal_injective

def baseFieldMap (g : ℕ) : FractionRing (BaseRing g) →+* TotalField g :=
  IsFractionRing.lift (g := (baseElement g).toRingHom) baseElement_injective

def familyCoordinate (M : ℕ) (c : Characteristic g M) : TotalField g :=
  algebraMap (TotalRing g) (TotalField g) (thetaCoordinate M c)

theorem familyCoordinate_ne_zero (M : ℕ) (c : Characteristic g M) : familyCoordinate M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (thetaCoordinate_ne_zero M c)

def familyDerivation (j : Fin g) : Derivation ℂ (TotalField g) (TotalField g) :=
  (exists_derivation_extend (nonZeroDivisors (TotalRing g)) (fibreDerivation j)).choose

@[simp]
theorem familyDerivation_algebraMap (j : Fin g) (F : TotalRing g) :
    familyDerivation j (algebraMap (TotalRing g) (TotalField g) F) =
      algebraMap (TotalRing g) (TotalField g) (fibreDerivation j F) :=
  (exists_derivation_extend (nonZeroDivisors (TotalRing g)) (fibreDerivation j)).choose_spec F

def familyCovector (M : ℕ) (e : Characteristic g M) (j : Fin g) : TotalField g :=
  baseElement g (baseScale g * nullMoment {j} M e)

def familyVolume (g c : ℕ) : TotalField g := c * baseElement g (baseScale g ^ 2)

structure ThetaBase (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (TotalField g)] where
  injective : Function.Injective (algebraMap B (TotalField g))
  mem_range : ∀ b : B, algebraMap B (TotalField g) b ∈ (baseFieldMap g).range
  isUnit_two : IsUnit (2 : B)
  root : B
  algebraMap_root : algebraMap B (TotalField g) root = algebraMap ℂ (TotalField g) (levelRoot M)
  null : Characteristic g M → B
  algebraMap_null : ∀ a, algebraMap B (TotalField g) (null a) = baseElement g (thetaNull M a)
  minor : (Fin g → Characteristic g M) → B
  algebraMap_minor : ∀ E, algebraMap B (TotalField g) (minor E) = c * baseElement g (gradientForm M E)
  span_minor : Ideal.span (Set.range minor) = ⊤
  span_null : ∀ s, Ideal.span (null '' {a | SameParity a s}) = ⊤

end AbcNumberFields.ThetaHeights
