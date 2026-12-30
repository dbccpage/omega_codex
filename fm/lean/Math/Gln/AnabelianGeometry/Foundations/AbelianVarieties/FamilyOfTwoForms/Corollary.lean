import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thE_of (hSt5 : BicanonicalAuxiliaryD) (hE6 : E6) : ThE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h8 hCz C hC hNH Δ π hM hO hF C' hC' hNH' Δ' π' hM' hO' hF'
    ks ks' hk hk' hOr hPr hI hI'
  exact hE6 p K k Ω hp hU h T hT C C' hC.1 hC'.1 π π' hM hM' hI hI' hO (by have := hNH.1; omega)
    (hSt5 p K k Ω hp hU h T hT h8 hCz C hC hNH Δ π hM hO hF C' hC' hNH' Δ' π' hM' hO' hF' ks ks' hk hk'
      hOr hPr)

end PadicSections.G.Mv
