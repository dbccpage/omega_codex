import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.GenericPointStep

noncomputable section

open Classical

namespace PadicSections.G.JacobianGeneratorsExistence

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem zKOfGc_of (hGv : GenericValuesStatement) (hJG : JacobianPointsPassToProducts) : JacobianHasGeneratingPoints := by
  intro p K₂ k Ω _ _ _ _ _ _ _ hp hU C hMd T Φ d η iJ hJd hT
  have hcl := (c0_of p K₂ k Ω hp hU).1
  obtain ⟨P, hP⟩ := (hGv p K₂ k Ω hp hU C hMd.1 (k0 K₂ k Ω)).1 hcl.2
  refine ⟨1, ![IntermediateField.adjoin k (C.ptF (k0 K₂ k Ω) P : Set Ω)],
    ![iJ.symm ⟨C.pnt P - C.pnt C.inf, PadicSections.G.GenericPointStep.pnt_sub_pnt_mem_Div0 hU hMd P C.inf⟩], ?_⟩
  exact hJG.1 p K₂ k Ω hp hU C.g T hT C Φ d η iJ hMd hJd P hP _ (by simp)

end PadicSections.G.JacobianGeneratorsExistence
