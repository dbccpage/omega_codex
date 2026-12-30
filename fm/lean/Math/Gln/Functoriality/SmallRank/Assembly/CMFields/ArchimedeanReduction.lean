import Gln.Functoriality.SmallRank.Assembly.CMFields.Functoriality
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerFamilies
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicTensorProduct
theorem archimedean_input_of_extended_form (h : MbX) : TensorProductLocalParameters.StrongMultiplicityOnePair := fun k _ n m ρ π e u l z e' u' l' z' a b h1 h2 u1 u2 i1 i2 g =>
  ⟨1, one_ne_zero, by
    have := h k n m ρ π e u l z e' u' l' z' a b h1 h2 u1 u2 i1 i2 g
    simp only [one_mul]
    exact this⟩
structure ArchimedeanReductionHypotheses : Prop where
  core : Core
  gal : PolarisedDeformation.GaloisRepresentationAtSplitPlace
  tt2 : CMBaseChange.ParahoricTensorTransfer
  bt2 : CMBaseChange.BaseChangeForTwistsUniform
  nv : UnitaryWhittaker.NonVanS
  mb : ArchimedeanWhittakerTheory.MbX
  ac : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete
  ar : ArchimedeanWhittakerTheory.R.RealArchimedeanFactorCodiscrete
namespace ArchimedeanReductionHypotheses
variable (O : ArchimedeanReductionHypotheses)
include O
theorem op1 : Op1 := ⟨O.core, ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb, O.ac, O.ar, ArchimedeanWhittakerTheory.tempered_at_infinity_of_nonvanishing O.core (archimedean_input_of_extended_form (ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb)) O.nv⟩
theorem op3 : FunctorialityHypotheses :=
  have e := CMBaseChange.cm_induction_and_baseChange (LocalLanglandsCorrespondence.inp O.core BaseChangeAndInduction.Main.archimedeanBaseChange_holds O.gal) O.bt2 (ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
  ⟨O.op1, O.tt2, O.gal, e.1, e.2.1, e.2.2.2.2⟩
end ArchimedeanReductionHypotheses
end TotallyRealFunctoriality
