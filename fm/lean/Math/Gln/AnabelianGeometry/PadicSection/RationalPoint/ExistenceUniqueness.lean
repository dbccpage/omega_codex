import Gln.AnabelianGeometry.PadicSection.RationalPoint.Pullback
import Gln.AnabelianGeometry.PadicSection.RationalPoint.Sections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Point

variable (hB : ∀ (p : ℕ) [Fact p.Prime] (X : Curve p), Nonempty (Constants X))
  (hC : ConfigurationStep)
include hB hC

theorem proPExistence_of (hT : TameLimitStep) (hN : NoNodeStep) (hM : CuspImageStep) :
    ProPExistence := by
  intro p _ X S hp hS h
  obtain ⟨B⟩ := hB p X
  obtain ⟨G, hG, ⟨C⟩⟩ := hC p X B hp
  obtain ⟨s, hs, hπ, hsS⟩ := Sections.exists_section G hS
  obtain ⟨E', _, _, _, π, α, β, x, f, H, hf, hfs, hfπ, hfx, hlift⟩ :=
    exists_pullback G.two_le B.isOpen hs hπ (Sections.isHodgeTateOver_range G hT hp C hS h hs hπ hsS)
  have ⟨hΓ, hc, hsurj, hpro, hsys, hmark, hW⟩ := H
  have hcurve := AbsoluteGrothendieck.CrossedProductExtension.localTheoremOneCusp_holds₂ p hp B.Γ E' π G.g 1 α β x hΓ hc hsurj hpro hsys hmark hW
    (hN p _ _ _ _ E' G.M π α β x f hp G.two_le H hf hfs hfπ hfx hG)
  obtain ⟨w, hw, hwf⟩ := hM p X B G E' π α β x f hp H hcurve hf hfs hfπ hfx
  refine ⟨w, (Sections.isProPoint_iff G).2 ⟨hw, fun σ hσ => ?_⟩⟩
  obtain ⟨e, he, hx⟩ := hlift (B.res σ)
  rw [← hsS σ hσ, ← he]
  exact hwf e hx

theorem proPUniqueness_of (hI : InjectivityStep) : ProPUniqueness := by
  intro p _ X S w w' hp hS hw hw'
  obtain ⟨B⟩ := hB p X
  obtain ⟨G, -, ⟨C⟩⟩ := hC p X B hp
  obtain ⟨hr, e⟩ := Sections.decomposition_eq G hS hw
  exact hI p X B G C w w' hp hw.isPlace hw'.isPlace hr
    (e.trans (Sections.decomposition_eq G hS hw').2.symm)

end MainClauses.AnabelianReciprocity.PadicSection.Point
