import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section
namespace PadicSections
namespace G
namespace DegreeZeroPrincipalCriterion
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem sum_zero_of_nonneg {E : HDiv k F} (h0 : ∀ V, 0 ≤ E V) (hs : E.sum (fun _ n => n) = 0) :
    E = 0 := by
  ext V
  by_contra hV
  have hmem : V ∈ E.support := Finsupp.mem_support_iff.2 hV
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => h0 W)).1 hs V hmem
  exact hV this

theorem principal_of_inRiemannRoch_of_deg_eq_zero [IsAlgClosed k] (hF : IsFunField k F) {D : HDiv k F} (hD : HDiv.deg D = 0)
    {h : F} (hh : h ≠ 0) (hL : InL D h) : D ∈ Prin k F := by
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k F hF
  obtain ⟨P, hP⟩ := hdiv h hh
  have hPd : HDiv.deg P = 0 := hdp P ⟨h, hh, hP⟩
  have he := PadicSections.G.DivisorDegreeElementary.add_effective_of_inRiemannRoch hL hP hu
  have hsum : (D + P).sum (fun _ n => n) = 0 := by
    rw [← PadicSections.G.DivisorDegreeElementary.deg_eq_sum hdeg1]
    have : HDiv.deg (D + P) = HDiv.deg D + HDiv.deg P := (degHom k F).map_add D P
    rw [this, hD, hPd, add_zero]
  have h0 := sum_zero_of_nonneg he hsum
  have hDP : D = -P := eq_neg_of_add_eq_zero_left h0
  rw [hDP]
  exact (Prin k F).neg_mem ⟨h, hh, hP⟩

theorem principal_iff_riemannRochSpace_ne_bot [IsAlgClosed k] (hF : IsFunField k F) {D : HDiv k F} (hD : HDiv.deg D = 0) :
    D ∈ Prin k F ↔ LSp D ≠ ⊥ := by
  constructor
  · rintro ⟨f, hf, hfD⟩
    have h2 := (PadicSections.G.DivisorDegreeElementary.inRiemannRoch_of_isDivOf hfD).2
    rw [Submodule.ne_bot_iff]
    exact ⟨f⁻¹, Submodule.subset_span h2, inv_ne_zero hf⟩
  · intro hne
    obtain ⟨h, hmem, hh⟩ := (Submodule.ne_bot_iff _).1 hne
    exact principal_of_inRiemannRoch_of_deg_eq_zero hF hD hh (PadicSections.G.DivisorDegreeElementary.inRiemannRoch_of_mem hmem)

theorem deg_mapDomain {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']
    (h1 : ∀ V : HPlace k F, V.deg = 1) (h2 : ∀ V : HPlace k' F', V.deg = 1)
    (e : HPlace k F → HPlace k' F') (D : HDiv k F) :
    HDiv.deg (D.mapDomain e) = HDiv.deg D := by
  rw [PadicSections.G.DivisorDegreeElementary.deg_eq_sum h2, PadicSections.G.DivisorDegreeElementary.deg_eq_sum h1]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

end DegreeZeroPrincipalCriterion
end G
end PadicSections
