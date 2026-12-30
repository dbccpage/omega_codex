import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part07

namespace ProPGrothendieck.CurveTowers.T.K
theorem gmN_of (xa : XA') (g2 : G2') : GM' := fun q a c₀ h₀ => by
  choose! f f1 f2 using g2 q
  obtain ⟨c, c1, h⟩ := gm_gen q a c₀ h₀ f f1
  exact ⟨c, c1, fun p _ Y T J _ v D ζ r N U s h1 h2 h3 h4 h5 hq => h p Y.Q T J v D ζ r _ _ Y.odd (fun j => ⟨(h5 j).1, (h5 j).2.1, (h5 j).2.2.1⟩)
    (xa p Y T J v D ζ r N U s h1 h2 h3 h4 h5 _ le_rfl) hq fun c k => f2 c k p Y T J v D ζ r N U s h1 h2 h3 h4 h5 hq⟩
end ProPGrothendieck.CurveTowers.T.K
