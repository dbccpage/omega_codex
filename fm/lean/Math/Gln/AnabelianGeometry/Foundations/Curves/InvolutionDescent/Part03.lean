import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Part02

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace KummerDescentProof

theorem kummerClassAntiInvariantDescent_of (hL : TowerLevelProperty) (hP0c : TowerPairThirdStep) (hPu : PuP) (hA6 : InfIsFunctionField) : KummerClassAntiInvariantDescent := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
    ω₂ hcomp χ' hlev y m f D heig hyf hf0 hdiv
  exact AntiInvariantDescentLemma.aux hL hP0c hPu hA6 p l K k hlp hK 𝒯 hT _ (PicardLevelTransport.sab_empty_rho_eq_sab_empty 𝒯) N hN hNn χ hχN s hs
    hgen Z hZ hZf hkeep hfix ω hω n hn H ω₂ hcomp χ' hlev y m f D heig hyf hf0 hdiv

end KummerDescentProof

end PadicSections.G.Mv
