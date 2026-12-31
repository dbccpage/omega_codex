module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import Gln.AbcConjecture.NumberFields.Preliminaries.Derivation.FractionRing

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Complex AbcNumberFields.Preliminaries₃

variable {g : ℕ}

def modularSub (g M : ℕ) : Subalgebra ℚ (BaseField g) :=
  (modularRing g M).map (IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g))

def modularField (g M : ℕ) : Subfield (BaseField g) :=
  Subfield.closure (modularSub g M : Set (BaseField g))

def chiCombinationForm (M : ℕ) (n : (Characteristic g 2 → Characteristic g M) → ℤ) : BaseRing g :=
  ∑ σ, (n σ : BaseRing g) * (transversalElement M σ).1

def jacobianScale (t : BaseIndex g) : BaseField g :=
  if t = none then
    algebraMap (BaseRing g) (BaseField g)
      (algebraMap ℂ (BaseRing g) ((2 * Real.pi * I) ^ Fintype.card (SiegelIndex g))⁻¹ * baseScale g ^ (2 * g + 3))
  else 1

def jacobianDerivation (t : BaseIndex g) : Derivation ℚ (BaseField g) (BaseField g) :=
  jacobianScale t •
    Derivation.toFractionRing (K := BaseField g)
      ((smoothRing.derivation (baseOpen g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (BaseRing g) (BaseRing g))

theorem det_jacobianDerivation (F : BaseIndex g → BaseRing g) :
    (Matrix.of fun a j : BaseIndex g => jacobianDerivation a (algebraMap (BaseRing g) (BaseField g) (F j))).det =
      algebraMap (BaseRing g) (BaseField g) (modularJacobian F) := by
  have hentry : ∀ a j, jacobianDerivation a (algebraMap (BaseRing g) (BaseField g) (F j)) =
      jacobianScale a * algebraMap (BaseRing g) (BaseField g)
        (smoothRing.derivation (baseOpen g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [jacobianDerivation, Derivation.smul_apply, smul_eq_mul, Derivation.toFractionRing_algebraMap]
    rfl
  have hmat : (Matrix.of fun a j : BaseIndex g =>
      jacobianDerivation a (algebraMap (BaseRing g) (BaseField g) (F j))) =
      Matrix.of fun a j => jacobianScale a *
        Matrix.transpose ((Matrix.of fun s t : BaseIndex g =>
          smoothRing.derivation (baseOpen g) (Pi.single t 1) (F s)).map (algebraMap (BaseRing g) (BaseField g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [hmat, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [jacobianScale, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [modularJacobian, Algebra.smul_def, ← mul_assoc, smoothRing.jacobian, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem chiCombinationForm_mem_modularRing (M : ℕ) (n : (Characteristic g 2 → Characteristic g M) → ℤ) :
    chiCombinationForm M n ∈ modularRing g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (transversalElement M σ).2

theorem modularSub_le_modularField (g M : ℕ) :
    (modularSub g M : Set (BaseField g)) ⊆ modularField g M :=
  Subfield.subset_closure

end AbcNumberFields.ThetaHeights
