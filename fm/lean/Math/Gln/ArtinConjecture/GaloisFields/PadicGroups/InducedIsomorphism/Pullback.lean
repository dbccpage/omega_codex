import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismSmallness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Reordering
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
noncomputable section
namespace ArtinGaloisProofs.LocalInductionIsomorphism

section pull
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : AdelicSymplecticBasics.Pl K} {w : AdelicSymplecticBasics.Pl L}
  {c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w}

theorem gm_reidx {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (g : AutomorphicComparison.GLv ι' v) :
    AutomorphicRepresentationsGL.Ld.gm c (Units.map (Matrix.reindexAlgEquiv (AdelicSymplecticBasics.Fv K v) (AdelicSymplecticBasics.Fv K v) e).toMulEquiv.toMonoidHom g) =
      Units.map (Matrix.reindexAlgEquiv (AdelicSymplecticBasics.Fv L w) (AdelicSymplecticBasics.Fv L w) e).toMulEquiv.toMonoidHom (AutomorphicRepresentationsGL.Ld.gm c g) := by
  ext i j
  simp [AutomorphicRepresentationsGL.Ld.gm, Matrix.GeneralLinearGroup.map, Matrix.reindexAlgEquiv, Matrix.reindex]

theorem pull_reidx {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (X : Rp (AutomorphicComparison.GLv ι w)) : AutomorphicRepresentationsGL.Ld.pull c (AutomorphicRepresentationsGL.reidx e X) = AutomorphicRepresentationsGL.reidx e (AutomorphicRepresentationsGL.Ld.pull c X) := by
  obtain ⟨Y, π⟩ := X
  simp only [AutomorphicRepresentationsGL.Ld.pull, AutomorphicRepresentationsGL.reidx]
  congr 1

theorem pull_tw (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {ι : Type} [Fintype ι] [DecidableEq ι] (X : Rp (AutomorphicComparison.GLv ι w)) (z : ℂ) :
    AutomorphicRepresentationsGL.Ld.pull c (X.tw z) = (AutomorphicRepresentationsGL.Ld.pull c X).tw z := by
  obtain ⟨Y, π⟩ := X
  simp only [AutomorphicRepresentationsGL.Ld.pull, AutomorphicComparison.Rp.tw]
  congr 1
  refine MonoidHom.ext fun g => ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  have hd : (AutomorphicRepresentationsGL.Ld.gm c g).val.det = c g.val.det := by
    simp only [AutomorphicRepresentationsGL.Ld.gm, Matrix.GeneralLinearGroup.map]
    exact (RingHom.map_det (c : AdelicSymplecticBasics.Fv K v →+* AdelicSymplecticBasics.Fv L w) g.val).symm
  rw [hd, h.nrm]
end pull

end ArtinGaloisProofs.LocalInductionIsomorphism
