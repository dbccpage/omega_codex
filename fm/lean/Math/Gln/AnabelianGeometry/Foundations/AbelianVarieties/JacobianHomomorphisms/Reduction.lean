import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.TateApproximationStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.LadicCombination

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem jacobianHomomorphismExistence_of_approximable (hA : PadicSections.G.TateBasisMatrixApproximation.TateMatrixApproximable) (hHm : ZarhinThetaJacobians.HomClosedUnderOperations) : JacobianHomomorphismExistence := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hUk hfg C C' hC hC' T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT'
    F F' _ _ _ _ hF hF' g g' j e j' e' hL hL' F₀ F₀' hK hK' l _ ζ n _ ι₀ Ψ hlp hZ hTl φ hφ
  obtain ⟨m, ι', Φm, hΦ, happ⟩ := hA p K k Ω hp hU hUk hfg C C' hC hC' T Φ d η i hJ hT T' Φ' d' η' i'
    hJ' hT' F F' hF hF' g g' j e j' e' hL hL' F₀ F₀' hK hK' l ζ n ι₀ Ψ hlp hZ hTl φ hφ
  have hH := (hHm p k k Ω hp hUk C.g C'.g C.g T T' T hT hT' hT).1
  obtain ⟨n₁, hn₁, r, c, u, hu, hc0, hci, hv⟩ := PadicSections.G.ClosureVectorAssembly.assemble (ZarhinThetaJacobians.Hom k T T')
    (fun u hu w hw => (hH u hu w hw).1) (fun u hu => (hH u hu u hu).2) ι₀ ι' Φm happ
  refine ⟨n₁, hn₁, r, c, u, hu, hc0, hci, ?_⟩
  intro v x D D' X X' h1 h2 h3 h4 h5
  rw [hΦ n₁ v x D D' X X' h1 h2 h3 h4 h5, hv v]

end PadicSections.G.Mv
