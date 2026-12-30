import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.HomomorphismOrigin
namespace ModularityOverCMFields
structure Ends : Prop where
  main : Main
  mainEnd : ModularityOverCMViaEndomorphismRing
  mainZ : HasseWeilCMField
  mainCond : FunctionalEquationConductorCMField
  auxiliaryCompatibilityDatum : EllipticLocalGlobalCompatibility
  modLift : ModLift
  modLift0 : ModularityLiftingWithoutRamanujan
  modLiftF : ModularityLiftingOrdinaryNoGenericity
  galCM : GaloisRepWeightZeroCMField
  weightZeroGaloisRepCM₂ : WeightZeroGaloisRepCM
  fontaineMazurWithoutRamanujan₂ : FontaineMazurWithoutRamanujan
  fontaineMazurOrdinaryNoGenericity : FontaineMazurOrdinaryCMNoGenericity
  fm : WithoutGenericity.FontaineMazurCrystallineCMSplit
  fmU : WithoutGenericity.FontaineMazurGL2CMUnramified
  fmF : WithoutGenericity.FontaineMazurCrystallineCMNoGenericity
  sys : DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM
  surf : PotentialRMSurfaceModularity
  surfL : PotentialRMSurfaceLFunction
  blindModularityMainTheorems : EllipticModularityCMField.Main ∧ OrdinaryModularityCMField.Main ∧ CrystallineAutomorphyCMField.Main ∧ AbelianSurfaceModularityStatement.Main
theorem endsOfVan (v : MiddleDegreeVanishing.Van) : Ends := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := main_results_of_degreeShifting (ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ v)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := fontaineMazur_of_vanishing v
  obtain ⟨c1, c2, c3, c4⟩ := freeOfVan v
  obtain ⟨d1, d2, d3⟩ := surfOfVan v
  exact ⟨a1, a2, a4, a5, a6, a7, b3, c2, a8, c3, b2, c1, b1, b6 DerivedPatching.boxFlU, c4 DerivedPatching.boxFlU, d3, d1, surfLOfVan v, a3, b5, b4, d2⟩
theorem main_theorems_of_comparison (b : UniformisedCohomology.Main) : Ends := endsOfVan (MiddleDegreeVanishing.vanishing_of_comparison b)
end ModularityOverCMFields
