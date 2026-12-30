import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.ScalingTranslation
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable (F : Type) [Field F] [Fintype F] {K : Type} [Field K] [CharP K 2] [Algebra F K] (a : K)
  [Fact (Irreducible (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a)))]

theorem algebraMap_unit_pow_three_ne_zero (u : Fˣ) : algebraMap F K ((u : F) ^ 3) ≠ 0 :=
  (_root_.map_ne_zero _).2 (pow_ne_zero _ u.ne_zero)

theorem algebraMap_cube_pow_twentyOne_eq_one (hF : Fintype.card F = 64) (u : Fˣ) :
    (algebraMap F K ((u : F) ^ 3)) ^ 21 = 1 := by
  rw [← map_pow, ← pow_mul, show 3 * 21 = Fintype.card F - 1 by rw [hF],
    FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, map_one]

theorem kloostermanFibreDeckAction_th (hF : Fintype.card F = 64) (u : Fˣ) :
    ratFuncScaleX (algebraMap F K ((u : F) ^ 3)) (algebraMap_unit_pow_three_ne_zero F u) (kloostermanRatFunc a) = kloostermanRatFunc a :=
  kloostermanRatFunc_th _ _ _ (by
    rw [← map_pow, ← pow_mul, show 3 * 21 = Fintype.card F - 1 by rw [hF],
      FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, map_one])

def kloostermanFibreDeckHom (hF : Fintype.card F = 64) (h : ShiftScaleGroup 2 F) :
    AdjoinRoot (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a)) →+* AdjoinRoot (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  artinSchreierScaleShiftHom (algebraMap F K ((h.2 : F) ^ 3)) (algebraMap_unit_pow_three_ne_zero F h.2) (kloostermanFibreDeckAction_th F a hF h.2)
    (Multiplicative.toAdd h.1).val

theorem kloostermanFibreDeckAction_mul (hF : Fintype.card F = 64) (h₁ h₂ : ShiftScaleGroup 2 F) :
    kloostermanFibreDeckHom F a hF (h₁ * h₂) = (kloostermanFibreDeckHom F a hF h₁).comp (kloostermanFibreDeckHom F a hF h₂) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : algebraMap F K (((h₁ * h₂).2 : F) ^ 3) =
      algebraMap F K ((h₁.2 : F) ^ 3) * algebraMap F K ((h₂.2 : F) ^ 3) := by
    rw [← map_mul, ← mul_pow]; rfl
  have : CharP (AdjoinRoot (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a))) 2 := charP_artinSchreier_adjoinRoot
  unfold kloostermanFibreDeckHom
  rw [artinSchreierScaleShiftHom_eq _ _ e _ (mul_ne_zero (algebraMap_unit_pow_three_ne_zero F h₁.2) (algebraMap_unit_pow_three_ne_zero F h₂.2)) _
    (kloostermanRatFunc_th _ _ _ (by rw [mul_pow, algebraMap_cube_pow_twentyOne_eq_one F hF, algebraMap_cube_pow_twentyOne_eq_one F hF, one_mul])) _ _ rfl]
  refine artinSchreierScaleShiftHom_mul _ _ _ _ _ _ _ _ _ _ _ ?_
  rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.natCast_val]
  exact ZMod.cast_add (dvd_refl 2) _ _

theorem kloostermanFibreDeckAction_one (hF : Fintype.card F = 64) : kloostermanFibreDeckHom F a hF 1 = RingHom.id _ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : algebraMap F K (((1 : ShiftScaleGroup 2 F).2 : F) ^ 3) = 1 := by
    rw [← map_one (algebraMap F K)]; congr 1; simp
  have en : (Multiplicative.toAdd (1 : ShiftScaleGroup 2 F).1).val = 0 := ZMod.val_zero
  unfold kloostermanFibreDeckHom
  rw [artinSchreierScaleShiftHom_eq _ 1 e _ one_ne_zero _ (kloostermanRatFunc_th _ _ _ (one_pow _)) _ 0 en]
  exact artinSchreierScaleShiftHom_one _ _

def kloostermanFibreDeckAction (hF : Fintype.card F = 64) : ShiftScaleGroup 2 F →*
    (AdjoinRoot (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a)) ≃ₐ[K] AdjoinRoot (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a))) where
  toFun h := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (kloostermanFibreDeckHom F a hF h)
      (kloostermanFibreDeckHom F a hF h⁻¹)
      (by rw [← kloostermanFibreDeckAction_mul, mul_inv_cancel, kloostermanFibreDeckAction_one])
      (by rw [← kloostermanFibreDeckAction_mul, inv_mul_cancel, kloostermanFibreDeckAction_one]))
    (fun c => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact artinSchreierScaleShiftHom_C _ (algebraMap_unit_pow_three_ne_zero F h.2) (kloostermanFibreDeckAction_th F a hF h.2) _ c)
  map_one' := AlgEquiv.ext fun x => by
    show kloostermanFibreDeckHom F a hF 1 x = x
    rw [kloostermanFibreDeckAction_one]; rfl
  map_mul' h₁ h₂ := AlgEquiv.ext fun x => by
    show kloostermanFibreDeckHom F a hF (h₁ * h₂) x = kloostermanFibreDeckHom F a hF h₁ (kloostermanFibreDeckHom F a hF h₂ x)
    rw [kloostermanFibreDeckAction_mul]; rfl

theorem kloostermanFibreDeckAction_z (hF : Fintype.card F = 64) (h : ShiftScaleGroup 2 F) :
    kloostermanFibreDeckAction F a hF h (artinSchreierCoordZ K 2 (kloostermanRatFunc a)) =
      algebraMap K _ (algebraMap F K ((h.2 : F) ^ 3)) * artinSchreierCoordZ K 2 (kloostermanRatFunc a) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact artinSchreierScaleShiftHom_z _ _ (kloostermanFibreDeckAction_th F a hF h.2) _

theorem kloostermanFibreDeckAction_y (hF : Fintype.card F = 64) (h : ShiftScaleGroup 2 F) :
    kloostermanFibreDeckAction F a hF h (artinSchreierCoordY K 2 (kloostermanRatFunc a)) =
      artinSchreierCoordY K 2 (kloostermanRatFunc a) + ((Multiplicative.toAdd h.1).val : AdjoinRoot (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact artinSchreierScaleShiftHom_y _ _ (kloostermanFibreDeckAction_th F a hF h.2) _

end

end G
end PadicSections
