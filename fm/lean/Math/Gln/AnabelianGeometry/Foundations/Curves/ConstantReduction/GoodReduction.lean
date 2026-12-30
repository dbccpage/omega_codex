import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ValuationWithUnits
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenericReduction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main03

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def existsGoodReductionDivisorPoints : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (E : B.HDiv κ F)
  (T : Finset (B.HPlace κ F)), ∃ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
    (rp : B.HPlace κ F → B.HPlace k L), IsConstantReduction (k := k) (L := L) w u rd rp ∧
    Module.finrank k (B.LSp (Finsupp.mapDomain rp E : B.HDiv k L)) = Module.finrank κ (B.LSp E) ∧
    Set.InjOn rp (T : Set (B.HPlace κ F))

theorem existsGoodReductionDivisorPoints_holds : existsGoodReductionDivisorPoints := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex E T
  obtain ⟨S1, hS1, hG⟩ := genericConstantReduction_holds k L κ F hL hF htr hcomp htop hex E
  obtain ⟨S2, hS2, hI⟩ := placeReductionInjectiveOnFinite_of_separated placesSeparatedByFunction_holds k L κ F hL hF htr hcomp htop hex T
  obtain ⟨t, ht⟩ : ∃ t : κ, Transcendental k t := by
    by_contra hno
    push Not at hno
    have : Algebra.IsAlgebraic k κ := ⟨fun t => not_not.1 (hno t)⟩
    have h0 : Algebra.trdeg k κ = 0 := trdeg_eq_zero_iff.2 this
    rw [htr] at h0
    exact one_ne_zero h0
  have hS : (0 : κ) ∉ S1 ∪ S2 := by
    rw [Finset.mem_union, not_or]; exact ⟨hS1, hS2⟩
  obtain ⟨w, hw, hk, hu⟩ := exists_valuationSubring_forall_valuation_eq_one t ht (S1 ∪ S2) hS
  obtain ⟨u, rd, rp, hRd⟩ := (constantReduction_holds k L κ F hL hF htr hcomp htop hex).1 w hw hk
  refine ⟨w, u, rd, rp, hRd, hG w u rd rp hRd (fun a ha => hu a (Finset.mem_union_left _ ha)),
    hI w u rd rp hRd (fun a ha => hu a (Finset.mem_union_right _ ha))⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
