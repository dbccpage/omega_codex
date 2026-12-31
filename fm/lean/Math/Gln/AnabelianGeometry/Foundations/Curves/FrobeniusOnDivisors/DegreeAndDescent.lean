import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.ReductionIntertwines
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PrincipalOfReductions

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem deg_frobeniusPullbackDivisor {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (E : B.HDiv κ F) :
    B.HDiv.deg (frobeniusPullbackDivisor q fr E) = q * B.HDiv.deg E := by
  have h1 : B.HDiv.deg (frobeniusPullbackDivisor q fr E) = (q : ℤ) • B.HDiv.deg (Finsupp.equivMapDomain fr.symm E) :=
    map_zsmul (B.degHom κ F) _ _
  rw [h1, Finsupp.equivMapDomain_eq_mapDomain, DegreeZeroPrincipalCriterion.deg_mapDomain (place_deg_eq_one_of_isAlgClosed₃ hF) (place_deg_eq_one_of_isAlgClosed₃ hF), smul_eq_mul]

theorem deg_frobeniusPullbackEnd_pow_eq_zero {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (E : B.HDiv κ F) (hE : B.HDiv.deg E = 0) (i : ℕ) :
    B.HDiv.deg ((frobeniusPullbackEnd q fr ^ i) E) = 0 := by
  induction i with
  | zero => simpa using hE
  | succ n ih => rw [pow_succ', Module.End.mul_apply, frobeniusPullbackEnd_apply, deg_frobeniusPullbackDivisor hF, ih, mul_zero]

theorem deg_aeval_frobeniusPullbackEnd_eq_zero {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (P : ℤ[X]) (E : B.HDiv κ F) (hE : B.HDiv.deg E = 0) :
    B.HDiv.deg (aeval (frobeniusPullbackEnd q fr) P E) = 0 := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  have : B.HDiv.deg (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i • frobeniusPullbackEnd q fr ^ i) E) =
      ∑ i ∈ Finset.range (P.natDegree + 1), B.HDiv.deg ((P.coeff i • frobeniusPullbackEnd q fr ^ i) E) := map_sum (B.degHom κ F) _ _
  rw [this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.smul_apply]
  have h2 : B.HDiv.deg (P.coeff i • (frobeniusPullbackEnd q fr ^ i) E) = P.coeff i • B.HDiv.deg ((frobeniusPullbackEnd q fr ^ i) E) :=
    map_zsmul (B.degHom κ F) _ _
  rw [h2, deg_frobeniusPullbackEnd_pow_eq_zero hF q fr E hE i, smul_zero]

theorem frobeniusDegree_J1F (siegelReductionExists₂ : ConstantReductionExists₂) (hGEN : GenericConstantReduction) {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
    (hL : B.IsFunField k L) (hF : B.IsFunField κ F) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    (hex : ∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F))
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (P : ℤ[X])
    (hJ : ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp → ∃ fr' : B.HPlace k L ≃ B.HPlace k L,
      (∀ x, rp (fr x) = fr' (rp x)) ∧ ∀ E E' : B.HDiv k L, B.HDiv.deg E = 0 →
        (∀ x, E' x = P.sum fun i a => a * (q : ℤ) ^ i * E ((⇑fr')^[i] x)) → E' ∈ B.Prin k L)
    (E : B.HDiv κ F) (hE : B.HDiv.deg E = 0) : aeval (frobeniusPullbackEnd q fr) P E ∈ B.Prin κ F := by
  refine mem_principal_of_reductions_principal siegelReductionExists₂ hGEN hL hF htr hcomp htop hex _ (deg_aeval_frobeniusPullbackEnd_eq_zero hF q fr P E hE) fun w u rd rp hR => ?_
  obtain ⟨fr', hc, hJ'⟩ := hJ w u rd rp hR
  rw [mapDomain_aeval_frobeniusPullbackEnd q fr fr' rp hc]
  refine hJ' _ _ ?_ fun x => aeval_frobeniusPullbackEnd_apply q fr' P _ x
  rw [DegreeZeroPrincipalCriterion.deg_mapDomain (place_deg_eq_one_of_isAlgClosed₃ hF) (place_deg_eq_one_of_isAlgClosed₃ hL)]; exact hE

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
