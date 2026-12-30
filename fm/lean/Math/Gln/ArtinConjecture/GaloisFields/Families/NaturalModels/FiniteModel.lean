import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.NaturalModel
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.LeftHomology
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedWeightModel
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem finiteCochainModelOfParts_core (h1 : ArtinGalois.Fam.NaturalFiniteCochainModel) (h2 : ArtinGalois.Fam.HeckeOpsExistOverPadicClosure) : ArtinGalois.Fam.FiniteCochainModel := by
  unfold ArtinGalois.Fam.FiniteCochainModel
  intro hO hG hF hOF B D c W0 C hD hC χ f0 hδ hr hE hn1 hn2 I hI hfin hcpl W ε εA cc U Uw hdata πU hπU
  obtain ⟨rkZ, dZ, hdd, uZ, tZ, huZ, htZ, hb, hcm, hR⟩ :=
    h1 hO hG hF hOF B D c W0 C hD hC χ f0 hδ hr hE hn1 hn2 I hI hfin hcpl W ε εA cc U Uw hdata πU hπU
  obtain ⟨ψT, ψU, hops⟩ :=
    h2 hO hG hF hOF B D c W0 C hD hC χ f0 hδ hr hE hn1 hn2 I hI hfin hcpl W ε εA cc U Uw hdata πU hπU
  have hOc : ∀ o : c.O, f0.range.subtype (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) =
      algebraMap c.O (Ql B.p) o := fun o => hE.1.1 o
  obtain ⟨G, hGb, -, hGt⟩ := hR (Ql B.p) f0.range.subtype hOc ψT ψU hops
  refine ⟨rkZ, dZ, hdd, uZ, tZ, huZ, htZ, hb, hcm, ?_, ?_⟩
  · intro m R _ _ φR hq ψT' ψU' hops'
    exact hR R φR hq.1 ψT' ψU' hops'
  · have hε : ε = fun u => Units.map f0.range.subtype.toMonoidHom (εA u) :=
      funext fun u => Units.ext (hdata.2.2.2.2.1 u).symm
    subst hε
    let e1 := LinearEquiv.ofBijective (HomologicalComplex.homologyMap G D.β).hom (hGb D.β)
    let e0 := ArtinGaloisProofs.FiniteModelGluing.hmE (d := fun i => (dZ i).map f0.range.subtype)
      (dd := fun i => by rw [← Matrix.map_mul, hdd i, Matrix.map_zero _ (map_zero _)]) D.β
    refine ⟨e1.symm.toLinearMap ∘ₗ e0.toLinearMap, ?_, ?_⟩
    · intro z _ hz
      have ha : e1.symm (e0 z) = e1.symm 0 := Eq.trans hz (map_zero e1.symm).symm
      have hb : e0 z = e0 0 := (e1.symm.injective ha).trans (map_zero e0).symm
      exact e0.injective hb
    · intro w j
      refine ⟨ψT w j, hops.1 w j, fun z => ?_⟩
      have hn := ArtinGaloisProofs.FiniteModelGluing.hmE_nat (dd := fun i => by rw [← Matrix.map_mul, hdd i, Matrix.map_zero _ (map_zero _)])
        (BaseChangedMatrixComplexHom dZ hdd f0.range.subtype (tZ (w, j)) (htZ (w, j))) (fun i => (tZ (w, j) i).map f0.range.subtype)
        ((htZ (w, j)).map f0.range.subtype) (fun i x => rfl) D.β z
      obtain ⟨hh⟩ := hGt (w, j)
      have hm := hh.homologyMap_eq D.β
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hm
      let x := e1.symm (e0 z)
      have hx' : (HomologicalComplex.homologyMap G D.β).hom x = e0 z := e1.apply_symm_apply (e0 z)
      have h3 := congrArg (fun φ => φ.hom x) hm
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h3
      rw [hx'] at h3
      have key : e0 (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) D.β z) = (HomologicalComplex.homologyMap G D.β).hom
          ((HomologicalComplex.homologyMap (cochainMapOfHom D (ψT w j)) D.β).hom x) := by
        rw [h3]; exact hn.symm
      show e1.symm (e0 (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) D.β z)) = _
      rw [key]
      exact e1.symm_apply_apply _

end ArtinGaloisProofs.TwistedWeightModel

theorem ArtinGalois.Fam.finiteCochainModelOfParts_holds : ArtinGalois.Fam.FiniteCochainModelOfParts := by
  unfold ArtinGalois.Fam.FiniteCochainModelOfParts
  exact ArtinGaloisProofs.TwistedWeightModel.finiteCochainModelOfParts_core
