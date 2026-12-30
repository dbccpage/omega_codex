import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.ZeroExponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.InflationEigenspaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.InflationPair
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem ArtinGalois.HarmonicCochainModel.inflationComparison_holds : ArtinGalois.HarmonicCochainModel.C4z := by
  unfold ArtinGalois.HarmonicCochainModel.C4z
  intro _ B D Uw S A M hex i
  refine ⟨(ArtinGaloisProofs.c4.inflationPairMor M hex).coh i, ?_, ?_, ?_, ?_⟩
  · exact (ArtinGaloisProofs.c4.infl_inj (ArtinGaloisProofs.c4.gp M) _ (ArtinGaloisProofs.c4.inflationPairMor_bijective M hex) i).injOn
  · exact fun x hx => ArtinGaloisProofs.c4.gE_map _ M.x hx
  · intro h0 y hy
    exact ArtinGaloisProofs.c4.infl_onto (ArtinGaloisProofs.c4.gp M) _ (ArtinGaloisProofs.c4.inflationPairMor_bijective M hex) M.x i h0 hy
  · intro w _ tw ψ hψ
    exact ⟨ArtinGaloisProofs.c4.push M hex ψ, ArtinGaloisProofs.c4.push_IsS2 M hex hψ,
      fun x _ => ArtinGaloisProofs.c4.infl_nat (ArtinGaloisProofs.c4.gp M) (ArtinGaloisProofs.c4.inflationPairMor M hex) ψ (ArtinGaloisProofs.c4.push M hex ψ) (ArtinGaloisProofs.c4.push_spec M hex ψ) i x⟩
end
