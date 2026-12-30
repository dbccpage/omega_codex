import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanPlaceAction

open PadicSections.B PadicSections.O

variable {F : Type} [Field F] [Fintype F] {Y : Type} [Field Y] [Algebra (AlgebraicClosure F) Y]
  {a₀ : F} {z y : Y} {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[AlgebraicClosure F] Y)}
  {s : ConstantPreservingAut₃ (AlgebraicClosure F) Y}

theorem act_z (hP : IsKloostermanFibre a₀ z y κ) (hs : IsFibreFrobenius z y s) (m : ℕ) (h : ShiftScaleGroup 2 F) :
    (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ z =
      algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) * z := by
  rw [ConstantPreservingAutPowers.mul_apply]
  change (ConstantPreservingAutPowers.pow s m).σ ((κ h⁻¹) z) = _
  rw [(hP.2.2.2.2.2 h⁻¹).1, map_mul, ArtinSchreierFrobeniusAction.pow_const s (fun a => by rw [hs.1, map_pow])
    m, ConstantPreservingAutPowers.pow_fix s z hs.2.1, ArtinSchreierFrobeniusAction.constF]
  simp

theorem act_y (hP : IsKloostermanFibre a₀ z y κ) (hs : IsFibreFrobenius z y s) (m : ℕ) (h : ShiftScaleGroup 2 F) :
    (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ y =
      y + ((Multiplicative.toAdd h⁻¹.1).val : Y) := by
  rw [ConstantPreservingAutPowers.mul_apply]
  change (ConstantPreservingAutPowers.pow s m).σ ((κ h⁻¹) y) = _
  rw [(hP.2.2.2.2.2 h⁻¹).2, map_add, ConstantPreservingAutPowers.pow_fix s y hs.2.2, map_natCast]

theorem orbits [CharP F 2] (hP : IsKloostermanFibre a₀ z y κ) (hs : IsFibreFrobenius z y s)
    (m : ℕ) (h : ShiftScaleGroup 2 F) (x : Y) :
    {w | ∃ n : ℕ, (⇑(ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ)^[n] x = w}.Finite := by
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  have : CharP Y 2 := charP_of_injective_algebraMap (algebraMap (AlgebraicClosure F) Y).injective 2
  set σ := (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ with hσ
  have hgen : ∀ a, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y) := hP.2.2.2.2.1
  refine FiniteOrbitIteration.gen σ ({z, y} : Set Y) ?_ ?_ hgen x
  · intro w hw
    rcases hw with rfl | rfl
    · refine FiniteOrbitIteration.stable σ (Set.finite_range
        (fun d : F => algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) d) * w)) ?_ ⟨1, by simp⟩
      rintro _ ⟨d, rfl⟩
      refine ⟨d * ((h.2 : F)⁻¹) ^ 3, ?_⟩
      have e : σ (algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) d) * w) =
          algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) d) *
            (algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) (((h.2 : F)⁻¹) ^ 3)) * w) := by
        rw [hσ, map_mul, ArtinSchreierFrobeniusAction.act_const hs, act_z hP hs, ArtinSchreierFrobeniusAction.constF]
      rw [e]
      simp only [map_mul, map_pow]
      ring
    · have hT : ((fun n : ℕ => w + (n : Y)) '' Set.Iio 2).Finite := (Set.finite_Iio 2).image _
      refine FiniteOrbitIteration.stable σ hT ?_ ⟨0, by norm_num, by simp⟩
      rintro _ ⟨n, -, rfl⟩
      refine ⟨((Multiplicative.toAdd h⁻¹.1).val + n) % 2, Nat.mod_lt _ (by norm_num), ?_⟩
      have e : σ (w + (n : Y)) = w + ((Multiplicative.toAdd h⁻¹.1).val : Y) + (n : Y) := by
        rw [hσ, map_add, act_y hP hs, map_natCast]
      show w + ((((Multiplicative.toAdd h⁻¹.1).val + n) % 2 : ℕ) : Y) = σ (w + (n : Y))
      rw [e, ← CharP.cast_eq_mod, Nat.cast_add]
      ring
  · intro c
    have hint : IsIntegral F c := Algebra.IsIntegral.isIntegral c
    have : FiniteDimensional F (IntermediateField.adjoin F ({c} : Set (AlgebraicClosure F))) :=
      IntermediateField.adjoin.finiteDimensional hint
    have : Finite (IntermediateField.adjoin F ({c} : Set (AlgebraicClosure F))) := Module.finite_of_finite F
    have hfin : ((IntermediateField.adjoin F ({c} : Set (AlgebraicClosure F)) :
        IntermediateField F (AlgebraicClosure F)) : Set (AlgebraicClosure F)).Finite :=
      Set.toFinite _
    refine (hfin.image (algebraMap (AlgebraicClosure F) Y)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨c ^ ((Fintype.card F ^ m) ^ n), pow_mem (IntermediateField.mem_adjoin_simple_self F c) _, ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, hσ, ArtinSchreierFrobeniusAction.act_const hs, pow_succ (Fintype.card F ^ m) n, pow_mul]

end KloostermanPlaceAction
end G
end PadicSections
