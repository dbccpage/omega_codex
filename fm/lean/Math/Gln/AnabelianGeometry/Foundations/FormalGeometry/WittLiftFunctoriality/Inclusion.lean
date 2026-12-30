import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.InclusionTransition
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.InclusionStatement
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionProof

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel ModelInclusionExistence

theorem sub0 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
    (Fb : Polynomial (Polynomial k)) : Subsingleton (LevelAdjoinRootRing om q 0 Fs Fb) := by
  have h := GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero om q 0 Fs Fb
  rw [pow_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

def ioF {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
    (Fb Fbt : Polynomial (Polynomial k))
    (ioS : ∀ n, LevelAdjoinRootRing om q (n + 1) Fs Fb →ₐ[WittLevelRing om q (n + 1)] LevelAdjoinRootRing om q (n + 1) Fs Fbt) :
    ∀ κ, LevelAdjoinRootRing om q κ Fs Fb →ₐ[WittLevelRing om q κ] LevelAdjoinRootRing om q κ Fs Fbt
  | 0 => AdjoinRoot.liftAlgHom _ (IsScalarTower.toAlgHom _ _ _) 0
      (by have := sub0 om q Fs Fbt; exact Subsingleton.elim _ _)
  | n + 1 => ioS n

theorem functionFieldModelInclusion_holds : FunctionFieldModelInclusion := by
  intro p _ K _ X _ hX om ha Kt hfd hKt y Fs th Fb hb tht Fbt hb' hP hP' hrel hf hf'
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  have hK : B.IsFunField X.k K := hX.2.2.1
  have hq : qq X = Nat.card X.k := rfl
  set j := algebraMap K Kt with hjdef
  have hj : ∀ a : X.k, j (algebraMap X.k K a) = algebraMap X.k Kt a := fun a =>
    (IsScalarTower.algebraMap_apply X.k K Kt a).symm
  choose rdA hrdA using fun n => TruncatedWittReduction.truncatedWitt_reduction_holds p X.k K hK y Fs th Fb hb om ha (qq X) rfl n
  choose rdB hrdB using fun n => TruncatedWittReduction.truncatedWitt_reduction_holds p X.k Kt hKt (j y) Fs tht Fbt hb' om ha (qq X) rfl n
  have hth : j th ∈ Algebra.adjoin X.k ({j y, (LinearFactorProduct₃ (j y) Fs)⁻¹, tht} : Set Kt) := by
    refine ModelInclusionIntegrality.int_mem (j y) Fs tht Fbt hb' (j th) ⟨Fb, hb.2.2.2.1, ?_⟩
    rw [← j_aeval j hj y, ← Polynomial.map_map, eval_map, eval₂_at_apply, hb.2.2.2.2.2.1, map_zero]
  choose ioS hioS hofS using fun n => exists_modelInclusion_comp_reduction om (qq X) Fs j hj hq n Fb Fbt y th tht hb (rdA n) (hrdA n)
    (rdB n) (hrdB n) hth
  refine ⟨ioF om (qq X) Fs Fb Fbt ioS, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ
    cases κ with
    | zero => intro a b _; exact @Subsingleton.elim _ (sub0 om (qq X) Fs Fb) a b
    | succ n =>
      exact FunctionFieldModelInclusion.liftInclusion_injective om (qq X) Fs j n Fb Fbt y th tht (rdA n) (hrdA n) (rdB n) (hrdB n)
        (ioS n) (hioS n)
  · intro κ a
    cases κ with
    | zero => exact @Subsingleton.elim _ (sub0 om (qq X) Fs Fbt) _ _
    | succ n =>
      exact FunctionFieldModelInclusion.inclusion_comm_frobeniusLift om (qq X) Fs j hq n Fb Fbt y th tht hb (rdA n) (hrdA n) (rdB n) (hrdB n)
        (ioS n) (hioS n) (hofS n) _ (Classical.choose_spec (hf.1 (n + 1))).1 _
        (Classical.choose_spec (hf'.1 (n + 1))).1 a
  · intro κ
    cases κ with
    | zero => exact @Subsingleton.elim _ (sub0 om (qq X) Fs Fbt) _ _
    | succ n => exact hofS n _
  · intro κ i
    cases κ with
    | zero => exact @Subsingleton.elim _ (sub0 om (qq X) Fs Fbt) _ _
    | succ n =>
      exact FunctionFieldModelInclusion.liftInclusion_liftedMvPolynomial_pow om (qq X) Fs j hq n Fb Fbt y th tht (rdA n) (hrdA n) (rdB n) (hrdB n)
        (ioS n) (hioS n) (hP i) (hP' i) (hrel i)
  · intro κ a
    cases κ with
    | zero => exact @Subsingleton.elim _ (sub0 om (qq X) Fs Fbt) _ _
    | succ n =>
      exact ModelInclusionReduction.liftInclusion_comm_transition om (qq X) Fs j hq n Fb Fbt y th tht hb (rdA n) (hrdA n) (rdA (n + 1))
        (hrdA (n + 1)) (rdB n) (hrdB n) (rdB (n + 1)) (hrdB (n + 1)) (ioS n) (hioS n) (hofS n)
        (ioS (n + 1)) (hioS (n + 1)) (hofS (n + 1)) _ (Classical.choose_spec (hf.2 (n + 1))) _
        (Classical.choose_spec (hf'.2 (n + 1))) a

end ModelInclusionProof
end G
end PadicSections
