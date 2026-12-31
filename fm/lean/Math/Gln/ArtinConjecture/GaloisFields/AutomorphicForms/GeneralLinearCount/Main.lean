import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.ReductionToUnitary
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.CongruenceCharacter
set_option autoImplicit false

theorem ArtinGalois.GL.theta_holds : ArtinGalois.GL.Theta := by
  intro k _ w N e ϖ ψ₀ β he hϖ
  refine ⟨ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta ϖ (e - 1) ψ₀ β, fun g hg h hh => ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta_mul hϖ (by omega) ψ₀ β hg hh,
    fun g hg => ArtinGaloisProofs.ConjugatePlaceMultiplicity.theta_one hϖ ψ₀ β (by rwa [show e - 1 + 1 = e by omega]),
    fun σ => ArtinGaloisProofs.ConjugatePlaceMultiplicity.mult_eq hϖ he ψ₀ β σ, ArtinGaloisProofs.ConjugatePlaceMultiplicity.index_bound N e he⟩

theorem ArtinGalois.GL.h_gl_holds : ArtinGalois.GL.H_gl := fun hS hX hG hD => ArtinGaloisProofs.ConjugatePlaceMultiplicity.reduce hS ArtinGalois.GL.theta_holds hX hG hD
