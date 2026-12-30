import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.QuadraticCoverStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {c d : F} {Y : Type} [Field Y]
  [Algebra (RatFuncClosure F) Y] {z y : Y} {σ : HE.GK (RatFunc F) →* RingAut Y}
  {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)} {io : Y ≃ₐ[RatFuncClosure F] Y}

theorem genericInvolution_z_ne (hG : IsKloostermanGenericCurve c d z y σ κ io) : io z ≠ z := by
  haveI : CharP Y 2 := charP_two_of_algebra_ratFuncClosure F Y
  intro h
  apply transcendental_add_involution hG
  rw [h, CharTwo.add_self_eq_zero]
  exact isAlgebraic_zero

theorem z_notMem_dicksonQuotientField (hG : IsKloostermanGenericCurve c d z y σ κ io) : z ∉ DicksonQuotientField io z y :=
  fun h => genericInvolution_z_ne hG (involution_fixes_dicksonQuotientField hG z h)

theorem adjoin_z_over_dicksonQuotient_eq_top (io : Y ≃ₐ[RatFuncClosure F] Y) (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    IntermediateField.adjoin (DicksonQuotientField io z y) ({z} : Set Y) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx := hG.2.2.2.2.1 x
  have hle : IntermediateField.adjoin (RatFuncClosure F) ({z, y} : Set Y) ≤
      (IntermediateField.adjoin (DicksonQuotientField io z y) ({z} : Set Y)).restrictScalars (RatFuncClosure F) := by
    rw [IntermediateField.adjoin_le_iff]
    intro u hu
    rcases hu with hu | hu
    · rw [hu, SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin (DicksonQuotientField io z y) ({z} : Set Y) (Set.mem_singleton z)
    · rw [Set.mem_singleton_iff] at hu
      rw [hu, SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.algebraMap_mem
        (IntermediateField.adjoin (DicksonQuotientField io z y) ({z} : Set Y))
        (⟨y, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩ : DicksonQuotientField io z y)
  exact hle hx

theorem aeval_quadratic_dicksonQuotient_eq_zero (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    aeval z (X ^ 2 + C (DicksonQuotientCoordW io z y) * X +
      C (algebraMap (RatFuncClosure F) (DicksonQuotientField io z y) (DicksonQuotientParam F c d))) = 0 := by
  haveI : CharP Y 2 := charP_two_of_algebra_ratFuncClosure F Y
  simp only [map_add, map_mul, aeval_X_pow, aeval_X, aeval_C]
  show z ^ 2 + (z + io z) * z + algebraMap (RatFuncClosure F) Y (DicksonQuotientParam F c d) = 0
  rw [← mul_involution_eq_dicksonQuotientParam hG]
  have : z ^ 2 + (z + io z) * z + z * io z = 2 * (z ^ 2 + z * io z) := by ring
  rw [this, CharTwo.two_eq_zero, zero_mul]

theorem finrank_dicksonQuotientField_eq_two (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    Module.finrank (DicksonQuotientField io z y) Y = 2 := by
  set S := DicksonQuotientField io z y
  set p : S[X] := X ^ 2 + C (DicksonQuotientCoordW io z y) * X +
      C (algebraMap (RatFuncClosure F) S (DicksonQuotientParam F c d)) with hp
  have hpne : p ≠ 0 := monic_quadratic_ne_zero _ _
  have hpd : p.natDegree ≤ 2 := by
    rw [hp]; compute_degree
  have hint : IsIntegral S z := by
    refine isAlgebraic_iff_isIntegral.mp ⟨p, hpne, aeval_quadratic_dicksonQuotient_eq_zero hG⟩
  have hdvd := minpoly.dvd S z (aeval_quadratic_dicksonQuotient_eq_zero hG)
  have hle : (minpoly S z).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hpne).trans hpd
  have hpos := minpoly.natDegree_pos hint
  have hne1 : (minpoly S z).natDegree ≠ 1 := by
    intro h1
    have hdeg : (minpoly S z).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), h1]; rfl
    obtain ⟨s, hs⟩ := minpoly.mem_range_of_degree_eq_one S z hdeg
    have hmem : algebraMap S Y s ∈ S := s.2
    rw [hs] at hmem
    exact z_notMem_dicksonQuotientField hG hmem
  rw [← IntermediateField.finrank_top', ← adjoin_z_over_dicksonQuotient_eq_top io hG, IntermediateField.adjoin.finrank hint]
  omega

def InvolutionOverDicksonQuotient (hG : IsKloostermanGenericCurve c d z y σ κ io) : Y ≃ₐ[DicksonQuotientField io z y] Y :=
  AlgEquiv.ofRingEquiv (f := io.toRingEquiv) fun s => involution_fixes_dicksonQuotientField hG s s.2

theorem involutionOverDicksonQuotient_ne (hG : IsKloostermanGenericCurve c d z y σ κ io) : InvolutionOverDicksonQuotient hG ≠ 1 := by
  intro h
  have := congrArg (fun t : Y ≃ₐ[DicksonQuotientField io z y] Y => t z) h
  exact genericInvolution_z_ne hG this

theorem constAut_involutionOverDicksonQuotient (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    ConstAutOfAlgEquiv ((InvolutionOverDicksonQuotient hG).restrictScalars (RatFuncClosure F)) = ConstAutOfAlgEquiv io := by
  have : (InvolutionOverDicksonQuotient hG).restrictScalars (RatFuncClosure F) = io := AlgEquiv.ext fun _ => rfl
  rw [this]

end G
end PadicSections
