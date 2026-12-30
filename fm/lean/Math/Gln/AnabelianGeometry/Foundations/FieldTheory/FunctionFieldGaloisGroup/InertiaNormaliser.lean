import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliserStatements

namespace PadicSections
namespace G

variable {p : ℕ} {ka E : Type} [Field ka] [Field E] [Algebra ka E]

theorem powerConjugateInInertia_of_isFunField₂ (L : GaloisInertiaProperties p ka E (HE.Cl E)) (hp : p.Prime) (hfin : Finite ka)
    (hc : CharP ka p) (hE : B.IsFunField ka E) (r : ℕ) [Fact r.Prime] (hrp : r ≠ p) :
    PowerConjugateInInertia p E r := by
  intro x y hx h1 hr a ha hn hrel
  obtain ⟨w, hw, hi⟩ := L.n1 r inferInstance (isFiniteFunctionFieldSetting_closure p ka hp hfin hc hE) hrp x y
    ((mem_geometricGroup_iff_mem_barPart p x).mpr hx) h1 ((proL_iff_isProPrimeElement r x).mp hr) a ha hn hrel
  exact ⟨w, hw, (isInertiaElement_iff_inertAt x w).mp hi⟩

theorem proPrimeFixesAtMostOnePlace_of_isFunField₂ (L : GaloisInertiaProperties p ka E (HE.Cl E)) (hp : p.Prime) (hfin : Finite ka)
    (hc : CharP ka p) (hE : B.IsFunField ka E) (r : ℕ) (hr0 : r.Prime) (hrp : r ≠ p) :
    ProPrimeFixesAtMostOnePlace E r := by
  intro z h1 hr w w' hw hw' hf hf'
  exact L.n2 r hr0 (isFiniteFunctionFieldSetting_closure p ka hp hfin hc hE) hrp z h1 ((proL_iff_isProPrimeElement r z).mp hr) w w'
    hw hw' ((fixesValuationSubring_closure_iff z w).mpr hf) ((fixesValuationSubring_closure_iff z w').mpr hf')

theorem normalizerFixesFixedPlaces_of_isFunField₂ (L : GaloisInertiaProperties p ka E (HE.Cl E)) (hp : p.Prime) (hfin : Finite ka)
    (hc : CharP ka p) (hE : B.IsFunField ka E) (r : ℕ) [Fact r.Prime] (hrp : r ≠ p) :
    NormalizerFixesFixedPlaces E r := by
  intro z h1 hr w hw hf y c hrel
  exact (fixesValuationSubring_closure_iff y w).mp (fixesValuationSubring_of_isConjugateAdicPower L (isFiniteFunctionFieldSetting_closure p ka hp hfin hc hE) hrp z h1
    ((proL_iff_isProPrimeElement r z).mp hr) w hw ((fixesValuationSubring_closure_iff z w).mpr hf) y c hrel)

theorem centralizerFixesFixedPlaces_of_isFunField₂ (L : GaloisInertiaProperties p ka E (HE.Cl E)) (hp : p.Prime) (hfin : Finite ka)
    (hc : CharP ka p) (hE : B.IsFunField ka E) (r : ℕ) (hr0 : r.Prime) (hrp : r ≠ p) :
    CentralizerFixesFixedPlaces E r := by
  intro z h1 hr w hw hf y hy
  exact (fixesValuationSubring_closure_iff y w).mp (fixesValuationSubring_of_commute L (isFiniteFunctionFieldSetting_closure p ka hp hfin hc hE) hr0 hrp z
    h1 ((proL_iff_isProPrimeElement r z).mp hr) w hw ((fixesValuationSubring_closure_iff z w).mpr hf) y hy)

end G
end PadicSections
