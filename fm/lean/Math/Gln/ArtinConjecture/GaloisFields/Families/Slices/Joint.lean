import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ZetaAndSlices
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.SlicedFamiliesZeta.slicedOfBaseAndExtension_holds : ArtinGalois.SlicedFamiliesZeta.SlicedOfBaseAndExtension := by
  unfold ArtinGalois.SlicedFamiliesZeta.SlicedOfBaseAndExtension
  intro _ h0 h1 J D c A 𝔊 φ0 𝓕 a b Sl Bz e1 e2 e3 e4 e5 T
  exact ⟨h0 J D c A 𝔊 φ0 𝓕 a b Sl Bz e1 e2 e3 e4 e5 T.X0 T.base,
    fun R => h1 J D c A 𝔊 φ0 𝓕 a b Sl Bz e1 e2 e3 e4 e5 T.X0 T.base R (T.fam R) (T.isBaseChangeFamily_fam R)⟩
