import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SpecialFibreReduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.ExistenceOfZeros
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem finitePlacesWithGivenValues_holds : FiniteSpecialFibreValues := by
  intro l _ Ω κ F _ _ _ _ b M S hS
  have hac : IsAlgClosed κ := b.ok.1.2.1
  have hfin : ∀ i : Fin M.n, {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1 ∨ ∃ c ∈ S, Val W (M.red i M.t) c}.Finite := by
    intro i
    obtain ⟨-, hu, hd, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
    rw [red_eq_residue_of_mem₃ M i _ (param_mem_partValuationRing M i)]
    have hg0 : M.R i ⟨M.t, param_mem_partValuationRing M i⟩ ≠ 0 := by
      simpa using aeval_reduced_param_ne_zero M i Polynomial.X Polynomial.X_ne_zero
    have hgc : ∀ c : κ, M.R i ⟨M.t, param_mem_partValuationRing M i⟩ - algebraMap κ _ c ≠ 0 := fun c => by
      simpa using aeval_reduced_param_ne_zero M i (Polynomial.X - Polynomial.C c) (Polynomial.X_sub_C_ne_zero c)
    refine ((Sa.finite_places_valuation_lt_one₂ hu hd (inv_ne_zero hg0)).union
      (hS.biUnion fun c _ => Sa.finite_places_valuation_lt_one₂ hu hd (hgc c))).subset ?_
    rintro W (hW | ⟨c, hc, hv⟩)
    · refine Or.inl ?_
      have h1 : 1 < W.1.valuation (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) := by
        rw [← not_le, W.1.valuation_le_one_iff]; exact hW
      show W.1.valuation (M.R i ⟨M.t, param_mem_partValuationRing M i⟩)⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
    · exact Or.inr (Set.mem_biUnion hc hv)
  refine (Set.finite_iUnion fun i => (hfin i).image (Sigma.mk i)).subset ?_
  rintro ⟨i, W⟩ h
  exact Set.mem_iUnion.2 ⟨i, W, h, rfl⟩
end PadicSections.G.LocalCurveModels
