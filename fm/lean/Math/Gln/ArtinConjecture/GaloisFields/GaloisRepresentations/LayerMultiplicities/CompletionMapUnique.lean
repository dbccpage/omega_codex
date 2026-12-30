import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open LocalCorrespondence (lf)

theorem over_f {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : RamanujanSelberg.Pl F}
    {w : RamanujanSelberg.Pl K} (e e' : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) (he' : e'.Over) : e.f = e'.f := by
  have hd : DenseRange (algebraMap F (v.adicCompletion F)) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F v
  have h := hd.equalizer e.cont e'.cont (funext fun a => by
    simp only [Function.comp_apply]
    exact (he a).trans (he' a).symm)
  exact RingHom.ext (congrFun h)

end ArtinGaloisProofs.layerMult
