import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.BasisStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem chartIntegralBasisExists_of_residuesFree (hnd : NoDefect₂) (hA : ChartIntegralityCriterion) (h1 : ResiduesFreeModule) (h2 : ResidueDegreeSumLeRank) (h3 : ResidueLiftsIndependent)
    (h4 : IntegralCoeffsUpToUnitDenominator) (h5 : DenominatorResidueOne) : ChartIntegralBasisExists := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨N, e, heI, hIn, hSp⟩ := h1 l Ω κ F b M
  have heV : ∀ s i, e s ∈ M.V i := fun s i => ((hA l Ω κ F b M (e s)).1 (heI s)).1 i
  have hli := h3 l Ω κ F b M N e heV hIn
  have hFin : FiniteDimensional Ω⟮M.t⟯ F := (PadicSections.G.HR.of_transc M.ff.1 M.ff.2.1).2
  have hle := hli.fintype_card_le_finrank
  have hge := h2 l Ω κ F b M N e heI hIn hSp
  have hnd' := hnd l Ω κ F b M
  have hcard : Fintype.card (Fin N) = Module.finrank Ω⟮M.t⟯ F := by
    rw [Fintype.card_fin] at hle ⊢; omega
  have hspan : Submodule.span Ω⟮M.t⟯ (Set.range e) = ⊤ := hli.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨N, e, heI, fun a ha => ?_, hIn⟩
  obtain ⟨p, D, hD, hDa⟩ := h4 l Ω κ F b M N e heV hIn a (fun i => ((hA l Ω κ F b M a).1 ha).1 i)
    (by rw [hspan]; exact Submodule.mem_top)
  exact h5 l Ω κ F b M N e heI hIn hSp a ha p D hD hDa

end PadicSections.G.LocalCurveModels
