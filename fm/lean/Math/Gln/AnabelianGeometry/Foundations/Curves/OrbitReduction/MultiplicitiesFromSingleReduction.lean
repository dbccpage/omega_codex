import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.SingleReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PullbackUnique
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

open Classical

namespace PadicSections.G.OrbitPushPullFromOnePoint

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.PointPairField PadicSections.G.OrbitPushPullOnePoint PadicSections.G.DivisorPullbackUniqueness

theorem orbitReductionPushPull_of_N1 (h1 : SingleReductionPullPush) : OrbitReductionPushPull := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E _ _ a b ι hE
  obtain ⟨κ, hκ⟩ := h1 p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ'
    Fk Fk' j e j' e' hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E a b ι hE
  refine ⟨κ, ?_⟩
  intro q q₀ s s₀ hs hs₀ w w₀ rd rd₀ rp rp₀ hR hR₀ hq hq₀ v v₀ rv rv₀ rp' rp₀' hR' hR₀' D' D'' hPu hPh
  obtain ⟨D1, D2, hP1, hH1, hk1⟩ := hκ q s hs w rd rp hR hq v rv rp' hR'
  obtain ⟨D3, D4, hP3, hH3, hk3⟩ := hκ q₀ s₀ hs₀ w₀ rd₀ rp₀ hR₀ hq₀ v₀ rv₀ rp₀' hR₀'
  have hD' : D' = D1 - D3 :=
    Pu_right_unique (PadicSections.G.exists_isUnif_of_isFunField₃ hE.1) (PadicSections.G.exists_isUnif_of_isFunField₃ hF') hE.2.1 hPu (isPullback_divisor_sub hP1 hP3)
  subst hD'
  have hD'' : D'' = D2 - D4 := Ph_right_unique hPh (isDivisorPushforward_sub hH1 hH3)
  rw [hD'', Finsupp.mapDomain_sub, smul_sub, hk1, hk3]

end PadicSections.G.OrbitPushPullFromOnePoint
