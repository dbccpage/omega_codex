import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.ExpandCongruence

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnFractions

open Polynomial PadicSections.G.StableImageTrace

variable {R : Type} [CommRing R] (Y : Finset R)

abbrev wA : A0 R Y := IsLocalization.Away.invSelf (VanishingPolyWithZero Y)

theorem loc_inj : Function.Injective (algebraMap R[X] (A0 R Y)) :=
  IsLocalization.injective (A0 R Y) (M := Submonoid.powers (VanishingPolyWithZero Y))
    (Submonoid.powers_le.2 (monic_Ep Y).mem_nonZeroDivisors)

theorem e_mul_w : algebraMap R[X] (A0 R Y) (VanishingPolyWithZero Y) * wA Y = 1 :=
  IsLocalization.Away.mul_invSelf (VanishingPolyWithZero Y)

def Phi (k : ℕ) : R[X] →ₗ[R] A0 R Y :=
  LinearMap.mulLeft R (wA Y ^ k) ∘ₗ (IsScalarTower.toAlgHom R R[X] (A0 R Y)).toLinearMap

theorem phi_apply (k : ℕ) (g : R[X]) : Phi Y k g = algebraMap R[X] (A0 R Y) g * wA Y ^ k := by
  simp [Phi, mul_comm]

theorem phi_inj (k : ℕ) : Function.Injective (Phi Y k) := by
  intro g h hgh
  rw [phi_apply, phi_apply] at hgh
  apply loc_inj Y
  have := congrArg (· * algebraMap R[X] (A0 R Y) (VanishingPolyWithZero Y) ^ k) hgh
  simp only [mul_assoc, ← mul_pow, mul_comm (wA Y), e_mul_w, one_pow, mul_one] at this
  exact this

abbrev PoleFiltrationDimension (k : ℕ) : ℕ := k * (Y.card + 2)

theorem fn_eq (k : ℕ) : PoleOrderFiltrationStep R Y k = Submodule.map (Phi Y k) (degreeLT R (PoleFiltrationDimension Y k + 1)) := by
  classical
  rw [degreeLT_eq_span_X_pow, Submodule.map_span, PoleOrderFiltrationStep]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨j, hj, hz⟩
    refine ⟨X ^ j, ⟨j, Nat.lt_succ_of_le hj, rfl⟩, ?_⟩
    rw [phi_apply, map_pow, ← hz, mul_assoc, ← mul_pow, e_mul_w, one_pow, mul_one]
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, Nat.le_of_lt_succ hj, ?_⟩
    rw [phi_apply, mul_assoc, ← mul_pow, mul_comm (wA Y), e_mul_w, one_pow, mul_one, map_pow]

def eF (k : ℕ) : degreeLT R (PoleFiltrationDimension Y k + 1) ≃ₗ[R] PoleOrderFiltrationStep R Y k :=
  (Submodule.equivMapOfInjective (Phi Y k) (phi_inj Y k) _).trans
    (LinearEquiv.ofEq _ _ (fn_eq Y k).symm)

theorem coe_poleFiltrationEquiv_apply (k : ℕ) (g : degreeLT R (PoleFiltrationDimension Y k + 1)) :
    ((eF Y k g : PoleOrderFiltrationStep R Y k) : A0 R Y) = Phi Y k g := rfl

instance fn_free (k : ℕ) : Module.Free R (PoleOrderFiltrationStep R Y k) :=
  Module.Free.of_equiv ((degreeLTEquiv R (PoleFiltrationDimension Y k + 1)).symm.trans (eF Y k))

instance fn_finite (k : ℕ) : Module.Finite R (PoleOrderFiltrationStep R Y k) :=
  Module.Finite.equiv ((degreeLTEquiv R (PoleFiltrationDimension Y k + 1)).symm.trans (eF Y k))

end PsiOnFractions
end G
end PadicSections
