import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldCard

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {ka ka' K' : Type} [Field ka] [Field ka'] [Field K'] [Algebra ka ka'] [Algebra ka' K']
  [Algebra ka K'] [IsScalarTower ka ka' K']

def placeRestrictConstants (y : B.HPlace ka' K') : B.HPlace ka K' :=
  ⟨y.1, fun c => by rw [IsScalarTower.algebraMap_apply ka ka' K']; exact y.2.1 _, y.2.2⟩

theorem placeRestrictConstants_val (y : B.HPlace ka' K') : (placeRestrictConstants (ka := ka) y).1 = y.1 := rfl

theorem placeRestrictConstants_inj : Function.Injective (placeRestrictConstants (ka := ka) (ka' := ka') (K' := K')) := by
  intro y z h
  exact Subtype.ext (congrArg (fun w : B.HPlace ka K' => w.1) h)

theorem placeRestrictConstants_surj [Algebra.IsIntegral ka ka'] :
    Function.Surjective (placeRestrictConstants (ka := ka) (ka' := ka') (K' := K')) := by
  intro W
  refine ⟨⟨W.1, fun c => ?_, W.2.2⟩, rfl⟩
  let g : ka →+* W.1 := (algebraMap ka K').codRestrict W.1 W.2.1
  have hg : (algebraMap W.1 K').comp g = (algebraMap ka' K').comp (algebraMap ka ka') := by
    ext a; exact IsScalarTower.algebraMap_apply ka ka' K' a
  have hi : IsIntegral W.1 (algebraMap ka' K' c) :=
    IsIntegral.map_of_comp_eq g (algebraMap ka' K') hg (Algebra.IsIntegral.isIntegral (R := ka) c)
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W.1) (K := K')).1 hi
  rw [← hb]; exact b.2

theorem placeRestrictConstants_deg [Finite ka] {m : ℕ} (hcard : Nat.card ka' = Nat.card ka ^ m)
    (y : B.HPlace ka' K') : (placeRestrictConstants (ka := ka) y).deg = m * y.deg := by
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  by_cases hfin : Finite (IsLocalRing.ResidueField y.1)
  · have h1 := card_pow_deg_eq_card_residueField (k := ka) (placeRestrictConstants (ka := ka) y) hfin
    have h2 := card_pow_deg_eq_card_residueField (k := ka') y hfin
    apply Nat.pow_right_injective hq
    show Nat.card ka ^ (placeRestrictConstants (ka := ka) y).deg = Nat.card ka ^ (m * y.deg)
    rw [h1, pow_mul, ← hcard, h2]
    rfl
  · have h1 := place_deg_eq_zero_of_infinite_residueField (k := ka) (placeRestrictConstants (ka := ka) y) hfin
    have h2 := place_deg_eq_zero_of_infinite_residueField (k := ka') y hfin
    rw [h1, h2, mul_zero]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
