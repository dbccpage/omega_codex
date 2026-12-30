import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.ForwardOrbit

noncomputable section

namespace PadicSections
namespace G
namespace ArtinSchreierFrobeniusAction

open PadicSections.B PadicSections.O

variable {p : ℕ} {F : Type} [Field F] [Fintype F] {Y : Type} [Field Y]
  [Algebra (AlgebraicClosure F) Y]

theorem pow_const (s : ConstantPreservingAut₃ (AlgebraicClosure F) Y)
    (hs : ∀ a : AlgebraicClosure F, s.σ (algebraMap _ Y a) = algebraMap _ Y (a ^ Fintype.card F))
    (m : ℕ) (a : AlgebraicClosure F) :
    (ConstantPreservingAutPowers.pow s m).σ (algebraMap _ Y a) = algebraMap _ Y (a ^ (Fintype.card F ^ m)) := by
  induction m with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ m ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, hs, ← pow_mul, pow_succ]

theorem constF (m : ℕ) (d : F) :
    (algebraMap F (AlgebraicClosure F) d) ^ (Fintype.card F ^ m) = algebraMap F (AlgebraicClosure F) d := by
  rw [← map_pow, FiniteField.pow_card_pow]

variable {t₀ : F} {z y : Y} {κ : ShiftScaleGroup p F →* (Y ≃ₐ[AlgebraicClosure F] Y)}
  {s : ConstantPreservingAut₃ (AlgebraicClosure F) Y}

theorem act_const (hs : IsFibreFrobenius z y s) (m : ℕ) (h : ShiftScaleGroup p F) (a : AlgebraicClosure F) :
    (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ (algebraMap _ Y a) =
      algebraMap _ Y (a ^ (Fintype.card F ^ m)) := by
  rw [ConstantPreservingAutPowers.mul_apply]
  change (ConstantPreservingAutPowers.pow s m).σ ((κ h⁻¹) (algebraMap _ Y a)) = _
  rw [AlgEquiv.commutes, pow_const s (fun a => by rw [hs.1, map_pow])]

theorem act_z (hP : IsArtinSchreierFibreAtRationalPoint p t₀ z y κ) (hs : IsFibreFrobenius z y s) (m : ℕ) (h : ShiftScaleGroup p F) :
    (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ z =
      algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) ((h.2 : F)⁻¹)) * z := by
  rw [ConstantPreservingAutPowers.mul_apply]
  change (ConstantPreservingAutPowers.pow s m).σ ((κ h⁻¹) z) = _
  rw [(hP.2.2.2.2 h⁻¹).1, map_mul, pow_const s (fun a => by rw [hs.1, map_pow]),
    ConstantPreservingAutPowers.pow_fix s z hs.2.1, constF]
  simp

theorem act_y (hP : IsArtinSchreierFibreAtRationalPoint p t₀ z y κ) (hs : IsFibreFrobenius z y s) (m : ℕ) (h : ShiftScaleGroup p F) :
    (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ y =
      y + ((Multiplicative.toAdd h⁻¹.1).val : Y) := by
  rw [ConstantPreservingAutPowers.mul_apply]
  change (ConstantPreservingAutPowers.pow s m).σ ((κ h⁻¹) y) = _
  rw [(hP.2.2.2.2 h⁻¹).2, map_add, ConstantPreservingAutPowers.pow_fix s y hs.2.2, map_natCast]

theorem orbits (hp : p.Prime) [CharP F p] (hP : IsArtinSchreierFibreAtRationalPoint p t₀ z y κ) (hs : IsFibreFrobenius z y s)
    (m : ℕ) (h : ShiftScaleGroup p F) (x : Y) :
    {w | ∃ n : ℕ, (⇑(ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ)^[n] x = w}.Finite := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have : CharP Y p := charP_of_injective_algebraMap (algebraMap (AlgebraicClosure F) Y).injective p
  set σ := (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ h⁻¹))).σ with hσ
  have hgen : ∀ a, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y) := hP.2.2.2.1
  refine FiniteOrbitIteration.gen σ ({z, y} : Set Y) ?_ ?_ hgen x
  · intro w hw
    rcases hw with rfl | rfl
    · refine FiniteOrbitIteration.stable σ (Set.finite_range
        (fun d : F => algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) d) * w)) ?_ ⟨1, by simp⟩
      rintro _ ⟨d, rfl⟩
      refine ⟨d * (h.2 : F)⁻¹, ?_⟩
      have e : σ (algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) d) * w) =
          algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) d) *
            (algebraMap (AlgebraicClosure F) Y (algebraMap F (AlgebraicClosure F) ((h.2 : F)⁻¹)) * w) := by
        rw [hσ, map_mul, act_const hs, act_z hP hs, constF]
      rw [e]
      simp only [map_mul]
      ring
    · have hT : ((fun n : ℕ => w + (n : Y)) '' Set.Iio p).Finite := (Set.finite_Iio p).image _
      refine FiniteOrbitIteration.stable σ hT ?_ ⟨0, hp.pos, by simp⟩
      rintro _ ⟨n, -, rfl⟩
      refine ⟨((Multiplicative.toAdd h⁻¹.1).val + n) % p, Nat.mod_lt _ hp.pos, ?_⟩
      have e : σ (w + (n : Y)) = w + ((Multiplicative.toAdd h⁻¹.1).val : Y) + (n : Y) := by
        rw [hσ, map_add, act_y hP hs, map_natCast]
      show w + ((((Multiplicative.toAdd h⁻¹.1).val + n) % p : ℕ) : Y) = σ (w + (n : Y))
      rw [e, ← CharP.cast_eq_mod, Nat.cast_add]
      ring
  · intro c
    have hint : IsIntegral F c := Algebra.IsIntegral.isIntegral c
    have : FiniteDimensional F (IntermediateField.adjoin F ({c} : Set (AlgebraicClosure F))) := IntermediateField.adjoin.finiteDimensional hint
    have : Finite (IntermediateField.adjoin F ({c} : Set (AlgebraicClosure F))) := Module.finite_of_finite F
    have hfin : ((IntermediateField.adjoin F ({c} : Set (AlgebraicClosure F)) : IntermediateField F (AlgebraicClosure F)) : Set (AlgebraicClosure F)).Finite :=
      Set.toFinite _
    refine (hfin.image (algebraMap (AlgebraicClosure F) Y)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨c ^ ((Fintype.card F ^ m) ^ n), pow_mem (IntermediateField.mem_adjoin_simple_self F c) _, ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, hσ, act_const hs, pow_succ (Fintype.card F ^ m) n, pow_mul]

end ArtinSchreierFrobeniusAction
end G
end PadicSections
