import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ConjugateHodgeTateWeights
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

theorem bridge (llc : LocalCorrespondence.LLC) {B : Base} {D : Datum B} (A : F0 D) (j0 : WeightGroup D →* A.Wax) (hJ : A.IsWeightToAxisArtinMap j0)
    (v : D.P) (P : Ideal Zb) (hP : P.IsMaximal) (hv : P.under (NumberField.RingOfIntegers D.F) = v.1.asIdeal)
    (hs : ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv) (j : Qb →+* Ql B.p) (hj : DworkFamily.St.Ind j P)
    (w : (WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hP hv).W) (u : (v.1.adicCompletionIntegers D.F)ˣ)
    (hu : ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) =
      (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hP hv) w : v.1.adicCompletion D.F)) :
    j0 (QuotientGroup.mk (atv v u)) = A.xi w := by
  obtain ⟨a, ε, r, hL⟩ := llc.2.2.1
  let pt : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hP hv
  let x : LocalCorrespondence.LF := LocalCorrespondence.lf v.1
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl x.K : pt.K ≃+* x.K) := LocalCorrespondence.model_aux_statement_holds x x (RingEquiv.refl _) continuous_id
  obtain ⟨ι, hι⟩ := LocalCorrespondence.dw4.1 x pt (RingEquiv.refl x.K) tp
  let M : LocalCorrespondence.LocalFieldModel x := hι.toModel₂ LocalCorrespondence.Fin0.dw3
  have ag := LocalCorrespondence.Fin0.artin_reciprocity_aux_holds WeilDeligneDictionary.Fin1.ovFact a hL.1 x M
  have e1 : M.θ (M.θ.symm w) = w := MulEquiv.apply_symm_apply _ _
  have img : RegularReciprocity.St.IsWeilGroupImage ι (M.θ.symm w) (w : AbsGaloisRat) := fun z => by
    have := M.eq (M.θ.symm w) z
    rw [e1] at this
    exact this
  have ar : ((a x (M.θ.symm w) : x.Kˣ) : x.K) = ((u : v.1.adicCompletionIntegers D.F) : x.K) := by
    rw [ag (M.θ.symm w), e1, hu]
    rfl
  have ov : RegularReciprocity.St.Over v.1 ι := fun b => hι.alg b
  have sp : RegularReciprocity.St.InduceSamePrime ι j P := ⟨hj, hι.ind⟩
  exact hJ.2 a ε r hL v ι j P ov sp hs u (M.θ.symm w) w img ar
end ArtinGaloisProofs.ConjugateHodgeTateWeights
