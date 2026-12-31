import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliser

namespace PadicSections
namespace G

variable (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E]

theorem powerConjugateInInertia_of_isFunField (hp : p.Prime) (hfin : Finite ka) (hc : CharP ka p) (hE : B.IsFunField ka E)
    (r : ℕ) [Fact r.Prime] (hrp : r ≠ p) : PowerConjugateInInertia p E r :=
  powerConjugateInInertia_of_isFunField₂ (galoisInertiaProperties_holds p ka E (HE.Cl E)) hp hfin hc hE r hrp

theorem EoN_fixesAtMostOnePlace (hp : p.Prime) (hfin : Finite ka) (hc : CharP ka p) (hE : B.IsFunField ka E)
    (r : ℕ) (hr0 : r.Prime) (hrp : r ≠ p) : ProPrimeFixesAtMostOnePlace E r :=
  proPrimeFixesAtMostOnePlace_of_isFunField₂ (galoisInertiaProperties_holds p ka E (HE.Cl E)) hp hfin hc hE r hr0 hrp

theorem normalizerFixesFixedPlaces_of_isFunField (hp : p.Prime) (hfin : Finite ka) (hc : CharP ka p) (hE : B.IsFunField ka E)
    (r : ℕ) [Fact r.Prime] (hrp : r ≠ p) : NormalizerFixesFixedPlaces E r :=
  normalizerFixesFixedPlaces_of_isFunField₂ (galoisInertiaProperties_holds p ka E (HE.Cl E)) hp hfin hc hE r hrp

theorem centralizerFixesFixedPlaces_of_isFunField (hp : p.Prime) (hfin : Finite ka) (hc : CharP ka p) (hE : B.IsFunField ka E)
    (r : ℕ) (hr0 : r.Prime) (hrp : r ≠ p) : CentralizerFixesFixedPlaces E r :=
  centralizerFixesFixedPlaces_of_isFunField₂ (galoisInertiaProperties_holds p ka E (HE.Cl E)) hp hfin hc hE r hr0 hrp

end G
end PadicSections
