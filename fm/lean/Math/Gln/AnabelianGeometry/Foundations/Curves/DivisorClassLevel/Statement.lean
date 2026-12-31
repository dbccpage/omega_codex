import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.ClosePoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem jl_congr_of_sub_mem_principal {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra κ F]
    [Algebra L F] {u : ValuationSubring F} {rp : B.HPlace κ F → B.HPlace k L} {ϖ : κ} {E E₂ : B.HDiv κ F}
    (h : IsLevelDivisorClass u rp ϖ E) (hE : E₂ - E ∈ B.Prin κ F) : IsLevelDivisorClass u rp ϖ E₂ := by
  obtain ⟨f, E', hf, hE', hP⟩ := h
  exact ⟨f, E', hf, hE', by convert add_mem hE hP using 1; abel⟩

theorem levelClass_zero {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {up : B.HPlace k L → B.HPlace κ F}
    {y : B.HPlace k L} (hup : (up y).1.comap (algebraMap L F) = y.1) {π : L} (hπ : B.IsUnif y π)
    {x : B.HPlace κ F} (hx : rp x = y) (h0 : vl x (algebraMap L F π) = 0) : x = up y := by
  obtain ⟨h1, hrdπ⟩ := hR.2.2.1 π
  have hz : x.1.valuation (algebraMap L F π) < 1 := by
    have := vl_zero_of_reduction hF hR hπ hx; rwa [h0, map_zero, sub_zero] at this
  have d1 := reducedUniformizer_disc hL hF hR hπ h1 hrdπ (fun x' hx' => reductionValue_mem hR hπ hx') hx hz x hx
  have d2 := reducedUniformizer_disc hL hF hR hπ h1 hrdπ (fun x' hx' => reductionValue_mem hR hπ hx')
    (rp_up_of_reduction hL hR hup) (valuation_algebraMap_uniformizer_lt_one₂ hπ hup) x hx
  rw [d1, if_pos rfl] at d2
  by_contra hne
  rw [if_neg hne] at d2
  exact one_ne_zero d2

def MultipleClassForcesLevel : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
  (rp : B.HPlace κ F → B.HPlace k L) (up : B.HPlace k L → B.HPlace κ F) (ϖ : κ) (g n : ℕ) (V₀ : Fin g → B.HPlace k L)
  (v : Fin g → B.HPlace κ F), IsConstantReduction w u rd rp → w.valuation ϖ < 1 → (∀ y, (up y).1.comap (algebraMap L F) = y.1) →
  B.IsGenus k L g → Function.Injective V₀ → Module.finrank k (B.LSp (∑ i, Finsupp.single (V₀ i) 1 : B.HDiv k L)) = 1 →
  (n : k) ≠ 0 → (∀ i, rp (v i) = V₀ i) →
  IsLevelDivisorClass u rp ϖ (n • ∑ i, (Finsupp.single (v i) 1 - Finsupp.single (up (V₀ i)) 1 : B.HDiv κ F)) →
  ∀ i π, B.IsUnif (V₀ i) π → w.valuation (vl (v i) (algebraMap L F π)) ≤ w.valuation ϖ

theorem nmQbO_of (h : ReductionLevelClassProperty → MultipleClassForcesLevel) : GenericFrameReductionFirst := by
  intro hJL k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex w u rd rp up ϖ g n V₀ E hR hϖ hup hg hinj h1 hn hE hJ
  obtain ⟨v, hEv, hv⟩ := constantPoint_exists hL hF hcomp htop hR up hup g V₀ hg hinj h1 E hE
  set c : B.HDiv κ F := ∑ i, (Finsupp.single (v i) 1 - Finsupp.single (up (V₀ i)) 1) with hc
  have hJc : IsLevelDivisorClass u rp ϖ (n • c) := jl_congr_of_sub_mem_principal hJ (by
    have : n • c - n • E = -(n • (E - c)) := by rw [smul_sub]; abel
    rw [this]; exact neg_mem (AddSubgroup.nsmul_mem _ hEv n))
  have hl := h hJL k L κ F hL hF htr hcomp htop hex w u rd rp up ϖ g n V₀ v hR hϖ hup hg hinj h1 hn hv hJc
  refine ⟨v, hEv, ?_, fun i => ⟨hv i, hl i⟩⟩
  obtain ⟨-, huL, -⟩ := PadicSections.V.CBaseT_base k L hL
  choose π hπ using fun i => huL (V₀ i)
  by_cases hϖ0 : ϖ = 0
  · subst hϖ0
    have hvu : ∀ i, v i = up (V₀ i) := by
      intro i
      refine levelClass_zero hL hF hR (hup _) (hπ i) (hv i) ?_
      have := hl i (π i) (hπ i)
      rw [map_zero] at this
      exact (w.valuation.zero_iff).1 (le_antisymm this zero_le)
    have hc0 : c = 0 := by
      rw [hc]; exact Finset.sum_eq_zero fun i _ => by rw [hvu i, sub_self]
    rw [hc0, sub_zero] at hEv
    refine ⟨fun _ => 0, 0, by simp, fun x => ?_, by simpa using hEv⟩
    simp [constantReduction_dvF_one hF]
  · exact jl_congr_of_sub_mem_principal (jl_of_close_points hL hF hR up hup g V₀ hinj ϖ hϖ0 hϖ v hv π hπ fun i => hl i (π i) (hπ i)) hEv

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
