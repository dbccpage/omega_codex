import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.RestrictAutomorphism

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Fintype F] {c d : F} {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y]
  {z y : Y} {σ : HE.GK (RatFunc F) →* RingAut Y} {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)}
  {io : Y ≃ₐ[RatFuncClosure F] Y}

def DicksonQuotientParam (F : Type) [Field F] (c d : F) : RatFuncClosure F :=
  algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F)

theorem involution_z_eq_dicksonQuotientParam_div (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    io z = algebraMap (RatFuncClosure F) Y (DicksonQuotientParam F c d) / z :=
  hG.2.2.2.2.2.2.2.2.2.2.2.1

theorem genericInvolution_y (hG : IsKloostermanGenericCurve c d z y σ κ io) : io y = y :=
  hG.2.2.2.2.2.2.2.2.2.2.2.2

theorem kloostermanGenericCurve_z_ne_zero (hG : IsKloostermanGenericCurve c d z y σ κ io) : z ≠ 0 := hG.2.2.1

theorem dicksonQuotientParam_ne_zero (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    algebraMap (RatFuncClosure F) Y (DicksonQuotientParam F c d) ≠ 0 := by
  intro h
  have h1 := involution_z_eq_dicksonQuotientParam_div hG
  rw [h, zero_div] at h1
  exact kloostermanGenericCurve_z_ne_zero hG (io.injective (h1.trans (map_zero io).symm))

theorem mul_involution_eq_dicksonQuotientParam (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    z * io z = algebraMap (RatFuncClosure F) Y (DicksonQuotientParam F c d) := by
  rw [involution_z_eq_dicksonQuotientParam_div hG, mul_div_cancel₀ _ (kloostermanGenericCurve_z_ne_zero hG)]

theorem genericInvolution_involution_z (hG : IsKloostermanGenericCurve c d z y σ κ io) : io (io z) = z := by
  have h := congrArg io (mul_involution_eq_dicksonQuotientParam hG)
  rw [map_mul, AlgEquiv.commutes, ← mul_involution_eq_dicksonQuotientParam hG] at h
  have hz : io z ≠ 0 := fun h0 => kloostermanGenericCurve_z_ne_zero hG (io.injective (h0.trans (map_zero io).symm))
  have := mul_left_cancel₀ hz (h.trans (mul_comm _ _))
  exact this

theorem genericInvolution_add_involution (hG : IsKloostermanGenericCurve c d z y σ κ io) : io (z + io z) = z + io z := by
  rw [map_add, genericInvolution_involution_z hG, add_comm]

theorem sq_add_eq_dicksonPolyRec_eval_trace (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    y ^ 2 + y = (DicksonPolyRec (algebraMap (RatFuncClosure F) Y (DicksonQuotientParam F c d)) 21).eval (z + io z) := by
  rw [← mul_involution_eq_dicksonQuotientParam hG, eval_dicksonPolyRec_formula, involution_z_eq_dicksonQuotientParam_div hG]
  exact hG.2.2.2.1

theorem galois_fixes_add_involution (hG : IsKloostermanGenericCurve c d z y σ κ io) (g : HE.GK (RatFunc F)) :
    σ g (z + io z) = z + io z := by
  rw [map_add, hG.2.2.2.2.2.2.2.2.1, (hG.2.2.2.2.2.2.1 g).1]

theorem galois_fixes_genericCurve_y (hG : IsKloostermanGenericCurve c d z y σ κ io) (g : HE.GK (RatFunc F)) :
    σ g y = y := (hG.2.2.2.2.2.2.1 g).2

abbrev DicksonQuotientField (io : Y ≃ₐ[RatFuncClosure F] Y) (z y : Y) : IntermediateField (RatFuncClosure F) Y :=
  IntermediateField.adjoin (RatFuncClosure F) ({z + io z, y} : Set Y)

theorem involution_fixes_dicksonQuotientField (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    ∀ x ∈ DicksonQuotientField io z y, io x = x := by
  intro x hx
  have h : (DicksonQuotientField io z y).toSubfield ≤ (io.toRingEquiv.toRingHom).eqLocusField (RingHom.id Y) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro u (⟨c', rfl⟩ | hu)
    · exact io.commutes c'
    · rcases hu with rfl | hu
      · exact genericInvolution_add_involution hG
      · rw [Set.mem_singleton_iff] at hu; subst hu; exact genericInvolution_y hG
  exact h hx

theorem galois_mem_dicksonQuotientField (hG : IsKloostermanGenericCurve c d z y σ κ io) (g : HE.GK (RatFunc F)) :
    ∀ x ∈ DicksonQuotientField io z y, σ g x ∈ DicksonQuotientField io z y := by
  refine ringEquiv_mem_adjoin_of_generators _ (σ g).toRingHom (fun c' => ⟨g c', hG.2.2.2.2.2.1 g c'⟩) ?_
  rintro s (rfl | hs)
  · show σ g (z + io z) ∈ _
    rw [galois_fixes_add_involution hG]; exact IntermediateField.subset_adjoin _ _ (Or.inl rfl)
  · rw [Set.mem_singleton_iff] at hs; subst hs
    show σ g s ∈ _
    rw [galois_fixes_genericCurve_y hG]; exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)

end G
end PadicSections
