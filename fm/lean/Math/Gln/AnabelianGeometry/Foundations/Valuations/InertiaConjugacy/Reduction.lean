import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Statements

namespace PadicSections
namespace G

theorem proInertiaConjugacyOfFunctionField_of_wild_compactness {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) [Fact r.Prime]
    (hE : InertiaKummerExponent p ka E A r) (hF : WildConjugacyToKummerPowerOnFinsets p ka E A r)
    (hC : WildInertiaCompactness p ka E A) (hWd : WildInertiaIsProP p ka E A) :
    ProInertiaConjugacyOfFunctionField p ka E A r := by
  intro hS hrp W hW τ t s ζ hI hR hK x hx hxR
  obtain ⟨b, hb⟩ := hE hS hrp W hW τ t s ζ hI hK x hx
  obtain ⟨u, hu, hcu⟩ := hC hS W x {i | (τ ^ (r ^ i.2)) i.1 = i.1}
    (fun i => (τ ^ PadicInt.appr b i.2) i.1)
    (fun S => hF hS hrp W hW τ t s ζ hI hR hK x hx hxR b hb S)
  refine ⟨u⁻¹, isInertiaElement_inv hu.1, by simpa using isProPrimeElement_zpow (hWd hS W hW u hu) (-1), b, ?_⟩
  intro N a ha
  have e := hcu (a, N) ha
  show u.symm (x (u.symm.symm a)) = _
  rw [AlgEquiv.symm_symm, e]
  exact u.symm_apply_apply _

end G
end PadicSections
