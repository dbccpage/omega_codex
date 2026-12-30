import Gln.ArtinConjecture.GaloisFields.LFunctions.GindikinHomotopy.Reduction
set_option autoImplicit false
noncomputable section
theorem ArtinGalois.ConeSegmentHomotopy.homotopyFormulaOfSegmentHomotopy_holds : ArtinGalois.ConeSegmentHomotopy.HomotopyFormulaOfSegmentHomotopy := by
  unfold ArtinGalois.ConeSegmentHomotopy.HomotopyFormulaOfSegmentHomotopy
  intro hGI hH hS hG hKB hFA hB1 hSt hK
  exact ArtinGaloisProofs.KernelIntegralGindikinTerm.homotopyFormulaOfDerivativeGrowth_split hGI hH hS hG hKB hFA hB1 hSt hK
