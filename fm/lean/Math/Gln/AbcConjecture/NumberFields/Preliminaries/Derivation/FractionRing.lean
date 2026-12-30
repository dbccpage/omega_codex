module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace AbcNumberFields.Preliminaries₃

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

open TrivSqZeroExt

def Derivation.dualNumberHom (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

omit [Algebra R K] [IsScalarTower R A K] in
theorem Derivation.dualNumberHom_isUnit (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (Derivation.dualNumberHom (K := K) D y) := by
  rw [isUnit_iff_isUnit_fst]
  simp [Derivation.dualNumberHom, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) y.2]

def Derivation.dualNumberLift (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (Derivation.dualNumberHom_isUnit (K := K) D)

omit [Algebra R K] [IsScalarTower R A K] in
private theorem dualNumberLift_algebraMap (D : Derivation R A A) (a : A) :
    Derivation.dualNumberLift (K := K) D (algebraMap A K a) =
      inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ _

omit [Algebra R K] [IsScalarTower R A K] in
private theorem fst_dualNumberLift (D : Derivation R A A) (x : K) :
    (Derivation.dualNumberLift (K := K) D x).fst = x := by
  have h : (fstHom K K K).toRingHom.comp (Derivation.dualNumberLift (K := K) D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp [dualNumberLift_algebraMap])
  exact RingHom.congr_fun h x

def Derivation.toFractionRing (D : Derivation R A A) : Derivation R K K where
  toFun x := (Derivation.dualNumberLift (K := K) D x).snd
  map_add' x y := by simp
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, snd_mul, fst_dualNumberLift, IsScalarTower.algebraMap_apply R A K,
      dualNumberLift_algebraMap]
    simp [D.map_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp [snd_mul, fst_dualNumberLift]
    ring

theorem Derivation.toFractionRing_algebraMap (D : Derivation R A A) (a : A) :
    Derivation.toFractionRing (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  change (Derivation.dualNumberLift (K := K) D (algebraMap A K a)).snd = _
  simp [dualNumberLift_algebraMap]

end AbcNumberFields.Preliminaries₃
