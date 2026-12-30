import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.KeyRelation
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def SaE3Setup : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁) (PL' ι : Type) (_ : Finite ι)
      (c' : PL' → Pic k' F') (cPT : HPlace k K₁ → ι → Pic k' F')
      (evb : ι → HPlace k K₁ → MvPolynomial (Fin 3) k), IsFunField k K₁ ∧
      (∀ Φ : Set (HPlace k K₁), Φ.Finite → ∃ Φ' : Set PL', Φ'.Finite ∧
        ∀ P' ∉ Φ', ∃ P ∉ Φ, ∃ T, cPT P T = c' P') ∧
      (∀ Φ' : Set PL', Φ'.Finite → ∃ Sg : Set (Pic k' F'), Sg.Finite ∧
        ∀ de ∈ DegreeZeroClasses₂ k' F', de ∉ Sg → ∃ P' ∉ Φ', ClassHasNoGoodReducedPair p l n (c' P' + de)) ∧
      {P' | ClassHasNoGoodReducedPair p l n (c' P')}.Finite ∧
      (∀ T s, N.Red s → {P | MvPolynomial.eval s (evb T P) = 0}.Finite) ∧
      ∀ T, {P | ¬ ClassHasNoGoodReducedPair p l n (cPT P T)}.Infinite → ∃ D : E2Data k K₁, BihomogeneousRelationHypotheses D ∧
        D.Red = N.Red ∧ D.De = N.De ∧ D.reducedPolynomial = evb T ∧
        ∀ P s s', D.Red s → D.Red s' →
          (D.Si P s s' ↔ ClassHasNoGoodReducedPair p l n (cPT P T + E3t n mp y g s - E3t n mp y g s'))

theorem fibreDifference_key_relation (hE2 : E2Claim) (h0 : NetMapDegreeZero₂) (hR : NetReducedOfDenominator) (hC : E3Comb) (hS : SaE3Setup) :
    SaE3Key := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI
  haveI : IsAlgClosed k := hI.2.2.2.2.2.2.1.1
  obtain ⟨K₁, _, _, PL', ι, _, c', cPT, evb, hK, hM, hV, hO, hev, hD⟩ :=
    hS p l n k F k' F' be mp y Z B₀ g W N φ hI
  refine hC k (Pic k' F') (DegreeZeroClasses₂ k' F') (ClassHasNoGoodReducedPair p l n) (E3t n mp y g) N.Red N.De
    (HPlace k K₁) PL' ι c' cPT evb (h0 p l n k F k' F' be mp y Z B₀ g W N φ hI) (hR k N)
    hM hV hO hev ?_
  intro T hT
  obtain ⟨D, hDy, hRed, hDe, hevb, hSi⟩ := hD T hT
  obtain ⟨r, hr, hfin⟩ := hE2 k K₁ hK D hDy
  refine ⟨r, hr, hfin.subset ?_⟩
  intro P hP hc
  apply hP
  intro s s' hs hs' hd hd' he hcc
  rw [← hRed] at hs hs'
  rw [← hDe] at hd hd'
  rw [← hevb] at he
  exact hc s s' hs hs' hd hd' he ((hSi P s s' hs hs').mpr hcc)

end G
end PadicSections

end
