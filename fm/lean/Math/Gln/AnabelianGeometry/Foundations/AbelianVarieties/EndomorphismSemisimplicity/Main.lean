import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.HeightPairing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.MatrixRepresentation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.RationalSubalgebra
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.SemisimpleSubalgebra

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem endomorphism_semisimplicity_of (hRk : HomFinitelyGeneratedIntegral) (hHn : AdjointClosedUnderOperations) (hHt : HeightStatement) (hH0 : H0) (hPl : ParallelogramBiadditivity) (hMx1 : TorsionMapsHaveIntegralMatrices) (hHm : HomClosedUnderOperations) : AdjointMatrixSpanSemisimple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι Ψ r Ef z hlp hGc hTl
  obtain ⟨mat, hmat, uniq, hmadd, hmcomp, hmid, hinj, hind⟩ :=
    PadicSections.G.EndomorphismAlgebraLemma.alg hMx1 hRk hHm hp hU hT hlp hGc hTl
  obtain ⟨P, hTwistDegreeConjSymm, hP0, hPan, hPad, hPsc⟩ := PadicSections.G.HomPairingForm.exists_hom_pairing_adjoint hHt hHn hH0 hHm hPl hp hU hT hGc
  have Hn0 := hHn p K k Ω hp hU h h h T T T hT hT hT
  have Hm0 := hHm p K k Ω hp hU h h h T T T hT hT hT
  have hHsHom : HomsWithAdjoint k T T ⊆ Hom k T T := fun u ⟨_, hu⟩ => hu.1
  have hid : AddMonoidHom.id (ThetaQuotientGroup T) ∈ HomsWithAdjoint k T T := ⟨_, Hn0.2.2.2.2.1⟩
  have hadd : ∀ u ∈ HomsWithAdjoint k T T, ∀ w ∈ HomsWithAdjoint k T T, u + w ∈ HomsWithAdjoint k T T := by
    rintro u ⟨u', hu⟩ w ⟨w', hw⟩
    exact ⟨u' + w', (Hn0.2.2.1 u w u' w' hu hw).1⟩
  have hneg : ∀ u ∈ HomsWithAdjoint k T T, -u ∈ HomsWithAdjoint k T T := by
    rintro u ⟨u', hu⟩
    exact ⟨-u', (Hn0.2.2.1 u u u' u' hu hu).2⟩
  have h0 : (0 : ThetaQuotientGroup T →+ ThetaQuotientGroup T) ∈ HomsWithAdjoint k T T := by
    have := hadd _ hid _ (hneg _ hid)
    rwa [add_neg_cancel] at this
  have hcomp : ∀ u ∈ HomsWithAdjoint k T T, ∀ w ∈ HomsWithAdjoint k T T, w.comp u ∈ HomsWithAdjoint k T T := by
    rintro u ⟨u', hu⟩ w ⟨w', hw⟩
    exact ⟨u'.comp w', Hn0.2.2.2.1 u u' w w' hu hw⟩
  have hAd' : ∀ v ∈ HomsWithAdjoint k T T, ∃ v' ∈ HomsWithAdjoint k T T, ∀ u w, u ∈ Hom k T T → w ∈ Hom k T T →
      P (v.comp u) w = P u (v'.comp w) := by
    rintro v ⟨v', hvv'⟩
    exact ⟨v', ⟨v, Hn0.2.1 v v' hvv'⟩, fun u w hu hw => hPad v v' u w hvv' hu hw⟩
  have hnsmHom : ∀ u ∈ Hom k T T, ∀ m : ℕ, m • u ∈ Hom k T T := by
    intro u hu m
    induction m with
    | zero => rw [zero_smul]; exact hHsHom h0
    | succ m ih => rw [succ_nsmul]; exact (Hm0.1 _ ih u hu).1
  obtain ⟨E, hEset, hfd, hrepE⟩ := PadicSections.G.EndomorphismSubalgebra.sub_alg (HomsWithAdjoint k T T) (Hom k T T) mat hHsHom h0 hadd hneg
    hcomp hid hmadd hmcomp hmid hind
  have hEs : MatricesOfMapsWithAdjoint k ι ι = mat '' HomsWithAdjoint k T T := by
    ext a
    exact ⟨fun ⟨u, hu, ha⟩ => ⟨u, hu, (uniq u a ha).symm⟩, fun ⟨u, hu, he⟩ => ⟨u, hu, he ▸ hmat u⟩⟩
  refine ⟨E, by rw [hEset, hEs], hfd, ?_⟩
  exact PadicSections.G.EndomorphismSemisimple.semis E (HomsWithAdjoint k T T) (Hom k T T) mat P (fun x hx => hrepE x hx)
    (fun u hu => by rw [← SetLike.mem_coe, hEset]; exact Submodule.subset_span ⟨u, hu, rfl⟩)
    hHsHom hcomp hmadd hmcomp hinj hnsmHom h0 hTwistDegreeConjSymm hP0 hPan hPsc hAd'

end PadicSections.G.ZarhinThetaJacobians
