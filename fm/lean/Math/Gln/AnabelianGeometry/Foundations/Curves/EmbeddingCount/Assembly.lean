import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Statements
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.Statements

noncomputable section

open Classical

namespace PadicSections.G.PullbackOrbitCountReduction

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.OrbitReductionCount PadicSections.G.Statements₇

theorem pullbackOrbitCount_of (hF : CoF) (hX : CoX) : PullbackOrbitCount := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E _ _ a b ι hE
  have hck : CharP k p := by
    have := hU.1
    exact charP_of_injective_algebraMap (algebraMap K k).injective p
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨κ, hκ⟩ := hF p k Fk E Ω hp hck hk hU.2.2.1 hF' hE.1 a (ι.comp a)
  refine ⟨κ, fun q s _ hq => ?_⟩
  have hc : s.w.comap (ι.comp a).toRingHom = q.1 := by
    ext f; exact hq f
  obtain ⟨D₁, hPu, hD⟩ := hκ q s.w hc
  refine ⟨D₁, hPu, fun W => ?_⟩
  rw [hX p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' j e j' e' hMd hMd' hJd hJd'
    hF' hF'' hL hL' P hP Q O hO hQ E a b ι hE s.w W.1]
  exact hD W

end PadicSections.G.PullbackOrbitCountReduction
