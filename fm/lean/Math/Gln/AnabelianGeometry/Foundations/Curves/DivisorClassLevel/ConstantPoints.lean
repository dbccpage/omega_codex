import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.DegreeSubSingle

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem constantPoint_exists {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y, (up y).1.comap (algebraMap L F) = y.1) (g : ℕ) (V₀ : Fin g → B.HPlace k L)
    (hg : B.IsGenus k L g) (hinj : Function.Injective V₀)
    (h1 : Module.finrank k (B.LSp (∑ i, Finsupp.single (V₀ i) 1 : B.HDiv k L)) = 1)
    (E : B.HDiv κ F) (hE : Finsupp.mapDomain rp E ∈ B.Prin k L) :
    ∃ v : Fin g → B.HPlace κ F, E - ∑ i, (Finsupp.single (v i) 1 - Finsupp.single (up (V₀ i)) 1) ∈ B.Prin κ F ∧
      ∀ i, rp (v i) = V₀ i := by
  have hgF : B.IsGenus κ F g := curveBaseChange_third_part_holds k L κ F ⟨hL, hF, hcomp, htop⟩ g hg
  have d1F := place_deg_eq_one_of_isAlgClosed₃ hF
  have d1L := place_deg_eq_one_of_isAlgClosed₃ hL
  have hEdeg : B.HDiv.deg E = 0 := by
    have := deg_eq_zero_of_principal hL hE
    rwa [DegreeZeroPrincipalCriterion.deg_mapDomain d1F d1L] at this
  set A : B.HDiv κ F := ∑ i, Finsupp.single (up (V₀ i)) 1 with hA
  have hMeanInnerSubDegree : B.HDiv.deg A = g := deg_sum_single_one_of_isAlgClosed hF g _
  set D : B.HDiv κ F := E + A with hD
  have hDdeg : B.HDiv.deg D = g := by
    have : B.HDiv.deg D = B.HDiv.deg E + B.HDiv.deg A := (B.degHom κ F).map_add E A
    rw [this, hEdeg, hMeanInnerSubDegree, zero_add]
  have hpos : 1 ≤ Module.finrank κ (B.LSp D) := by
    have := (hgF.1 D).2; rw [hDdeg] at this; omega
  obtain ⟨f, hfm, hf0⟩ : ∃ f ∈ B.LSp D, f ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hb; rw [hb, finrank_bot] at hpos; omega
  obtain ⟨-, hu, hdv, -⟩ := PadicSections.V.CBaseT_base κ F hF
  obtain ⟨Df, hDf⟩ := hdv f hf0
  have hDfdeg : B.HDiv.deg Df = 0 := deg_eq_zero_of_principal hF ⟨f, hf0, hDf⟩
  set P : B.HDiv κ F := D + Df with hPdef
  have hP0 : ∀ V, 0 ≤ P V := DivisorDegreeElementary.add_effective_of_inRiemannRoch (DivisorDegreeElementary.inRiemannRoch_of_mem hfm) hDf hu
  obtain ⟨a, ha⟩ := hR.2.2.2.1 f
  have ha0 : a ≠ 0 := by
    rintro rfl; apply hf0; simpa using ha
  set f' : F := f * algebraMap κ F a⁻¹ with hf'
  have hf'v : u.valuation f' = 1 := by
    rw [hf', map_mul, ha, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have hf'u : f' ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hf'v)
  have hunit : IsUnit (⟨f', hf'u⟩ : u) := (u.valuation_eq_one_iff _).2 hf'v
  have hrd : rd ⟨f', hf'u⟩ ≠ 0 := (hunit.map rd).ne_zero
  have h6 := hR.2.2.2.2.2.1 ⟨f', hf'u⟩ hrd
  have hf'0 : f' ≠ 0 := by
    rw [hf']; exact mul_ne_zero hf0 (by simpa using ha0)
  have hDf' : dvF κ f' = Df := by
    refine dvF_eq hF hf'0 fun V t ht => ?_
    rw [hf', map_mul, PoleOrderDivisor.val_const V (inv_ne_zero ha0), mul_one]; exact hDf V t ht
  have hred : Finsupp.mapDomain rp Df ∈ B.Prin k L := by
    rw [← hDf']; simp only at h6; rw [← h6]; exact ⟨_, hrd, RiemannRochSpaceMembership.isDivOf_functionDivisor hL hrd⟩
  have hmapA : Finsupp.mapDomain rp A = ∑ i, Finsupp.single (V₀ i) 1 := by
    rw [hA, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapDomain_single, rp_up_of_reduction hL hR (hup _)]
  have hPB : Finsupp.mapDomain rp P - ∑ i, Finsupp.single (V₀ i) 1 ∈ B.Prin k L := by
    rw [hPdef, hD, Finsupp.mapDomain_add, Finsupp.mapDomain_add, hmapA]
    have e : Finsupp.mapDomain rp E + ∑ i, Finsupp.single (V₀ i) (1 : ℤ) + Finsupp.mapDomain rp Df -
        ∑ i, Finsupp.single (V₀ i) 1 = Finsupp.mapDomain rp E + Finsupp.mapDomain rp Df := by abel
    rw [e]; exact add_mem hE hred
  have hmapP := effective_divisor_eq_of_finrank_eq_one hL (mapDomain_apply_nonneg₂ rp P hP0) (nonneg_sum g V₀) h1 hPB
  have hPsum : P.sum (fun _ n => n) = g := by
    rw [← DivisorDegreeElementary.deg_eq_sum d1F]
    have : B.HDiv.deg P = B.HDiv.deg D + B.HDiv.deg Df := (B.degHom κ F).map_add D Df
    rw [this, hDdeg, hDfdeg, add_zero]
  obtain ⟨Q, hQ⟩ := DivisorDegreeElementary.eff_decomp g P hP0 hPsum
  have hm : ∑ j, Finsupp.single (rp (Q j)) (1 : ℤ) = ∑ i, Finsupp.single (V₀ i) 1 := by
    rw [← hmapP, hQ, Finsupp.mapDomain_finsetSum]
    simp [Finsupp.mapDomain_single]
  obtain ⟨v, hv, hvs⟩ := exists_numbering_sum_single_eq g Q rp V₀ hinj hm
  refine ⟨v, ?_, hv⟩
  have e2 : E - ∑ i, (Finsupp.single (v i) (1 : ℤ) - Finsupp.single (up (V₀ i)) 1) = -Df := by
    rw [Finset.sum_sub_distrib, hvs, ← hQ, hPdef, hD, ← hA]; abel
  rw [e2]; exact neg_mem ⟨f, hf0, hDf⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
