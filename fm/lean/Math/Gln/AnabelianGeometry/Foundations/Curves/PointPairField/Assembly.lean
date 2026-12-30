import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Statements

noncomputable section

open Classical

namespace PadicSections.G.OrbitCorrespondenceFromField

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.PointPairField

theorem orbitReductionCorrespondence_of_FN (hF : ExistsPointPairField) (hN : OrbitReductionPushPull) : OrbitReductionCorrespondence := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ
  obtain ⟨E, iE, iA, a, b, ι, hfacts⟩ := hF p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ'
    Fk Fk' j e j' e' hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ
  obtain ⟨κ, hκ⟩ := hN p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ'
    Fk Fk' j e j' e' hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E a b ι hfacts
  exact ⟨κ, E, iE, iA, hfacts.1, a, b, hfacts.2.1, hκ⟩

end PadicSections.G.OrbitCorrespondenceFromField
