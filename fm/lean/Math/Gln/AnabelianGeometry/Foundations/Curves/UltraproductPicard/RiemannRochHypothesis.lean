import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Representatives
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.BoundedUniformizer
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

theorem riemann_roch_input_of_genus (g : ℤ) : PadicSections.G.PicZeroUltraproduct₂.HasRiemannRochFacts g := by
  intro K F _ _ _ hK hF hg
  haveI := hK
  obtain ⟨-, hu, hdiv, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hdp := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed K F hF
  refine ⟨hdeg1, ?_, hu, hdiv, fun D hD => AddMonoidHom.mem_ker.2 (hdp D hD), ?_⟩
  · exact ⟨Classical.arbitrary _⟩
  · intro f r Q n hf hD
    have hL := (PadicSections.G.DivisorDegreeElementary.inRiemannRoch_of_isDivOf hD).1
    have hneg : -(∑ j, Finsupp.single (Q j) (n j)) = ∑ j, Finsupp.single (Q j) (-(n j)) := by
      simp [Finset.sum_neg_distrib, Finsupp.single_neg]
    rw [hneg] at hL
    have h := PadicSections.G.UltralimitFunctionField.riemannRochElementDegreeBound_of_isGenus hK hF hg r Q (fun j => -(n j)) f ((PadicSections.V.CPMove_mem _ f).2 hL)
    have h2 : (functionDegree₂ K F f : ℤ) ≤ ((∑ j, (-(n j)).natAbs : ℕ) : ℤ) := by exact_mod_cast h
    simpa [Int.natCast_natAbs] using h2

end UltralimitFunctionField
end G
end PadicSections
