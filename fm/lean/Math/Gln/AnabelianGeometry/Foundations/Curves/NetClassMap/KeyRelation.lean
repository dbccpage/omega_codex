import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def E3Comb : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [AddCommGroup A] (A0 : AddSubgroup A) (cc : A → Prop)
    (t : (Fin 3 → k) → A) (Red : (Fin 3 → k) → Prop) (De : MvPolynomial (Fin 3) k)
    (PL PL' ι : Type) [Finite ι] (c' : PL' → A) (cPT : PL → ι → A)
    (evb : ι → PL → MvPolynomial (Fin 3) k),
    (∀ s, t s ∈ A0) → (∀ s, MvPolynomial.eval s De ≠ 0 → Red s) →
    (∀ Φ : Set PL, Φ.Finite → ∃ Φ' : Set PL', Φ'.Finite ∧
      ∀ P' ∉ Φ', ∃ P ∉ Φ, ∃ T, cPT P T = c' P') →
    (∀ Φ' : Set PL', Φ'.Finite → ∃ Sg : Set A, Sg.Finite ∧
      ∀ de ∈ A0, de ∉ Sg → ∃ P' ∉ Φ', cc (c' P' + de)) →
    {P' | cc (c' P')}.Finite →
    (∀ T s, Red s → {P | MvPolynomial.eval s (evb T P) = 0}.Finite) →
    (∀ T, {P | ¬ cc (cPT P T)}.Infinite → ∃ r : MvPolynomial (Fin 3 ⊕ Fin 3) k, r ≠ 0 ∧
      {P | ¬ ∀ s s', Red s → Red s' → MvPolynomial.eval s De ≠ 0 →
        MvPolynomial.eval s' De ≠ 0 → MvPolynomial.eval s (evb T P) ≠ 0 →
        cc (cPT P T + t s - t s') → MvPolynomial.eval (Sum.elim s s') r = 0}.Finite) →
    ∃ r : MvPolynomial (Fin 3 ⊕ Fin 3) k, r ≠ 0 ∧ ∀ s, MvPolynomial.eval s De ≠ 0 →
      ∃ Sg : Set A, Sg.Finite ∧ ∀ s', MvPolynomial.eval s' De ≠ 0 →
        t s - t s' ∉ Sg → MvPolynomial.eval (Sum.elim s s') r = 0

def E3Setup : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetStandingData p l n be mp y Z B₀ g W N φ →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁) (PL' ι : Type) (_ : Finite ι)
      (c' : PL' → Pic k' F') (cPT : HPlace k K₁ → ι → Pic k' F')
      (evb : ι → HPlace k K₁ → MvPolynomial (Fin 3) k), IsFunField k K₁ ∧
      (∀ Φ : Set (HPlace k K₁), Φ.Finite → ∃ Φ' : Set PL', Φ'.Finite ∧
        ∀ P' ∉ Φ', ∃ P ∉ Φ, ∃ T, cPT P T = c' P') ∧
      (∀ Φ' : Set PL', Φ'.Finite → ∃ Sg : Set (Pic k' F'), Sg.Finite ∧
        ∀ de ∈ DegreeZeroClasses k' F', de ∉ Sg → ∃ P' ∉ Φ', ClassHasNoGoodReducedPair p l n (c' P' + de)) ∧
      {P' | ClassHasNoGoodReducedPair p l n (c' P')}.Finite ∧
      (∀ T s, N.Red s → {P | MvPolynomial.eval s (evb T P) = 0}.Finite) ∧
      ∀ T, {P | ¬ ClassHasNoGoodReducedPair p l n (cPT P T)}.Infinite → ∃ D : E2Data k K₁, BihomogeneousRelationHypotheses D ∧
        D.Red = N.Red ∧ D.De = N.De ∧ D.reducedPolynomial = evb T ∧
        ∀ P s s', D.Red s → D.Red s' →
          (D.Si P s s' ↔ ClassHasNoGoodReducedPair p l n (cPT P T + E3t n mp y g s - E3t n mp y g s'))

def NetReducedOfDenominator : Prop :=
  ∀ (k : Type) [Field k] (N : VectorNetData k) (s : Fin 3 → k), MvPolynomial.eval s N.De ≠ 0 → N.Red s

theorem netKeyRelation_of_combinatorial_step (hE2 : E2Claim) (h0 : NetMapDegreeZero) (hR : NetReducedOfDenominator) (hC : E3Comb) (hS : E3Setup) :
    NetKeyRelation := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI
  haveI : IsAlgClosed k := hI.2.2.2.2.2.2.1.1
  obtain ⟨K₁, _, _, PL', ι, _, c', cPT, evb, hK, hM, hV, hO, hev, hD⟩ :=
    hS p l n k F k' F' be mp y Z B₀ g W N φ hI
  refine hC k (Pic k' F') (DegreeZeroClasses k' F') (ClassHasNoGoodReducedPair p l n) (E3t n mp y g) N.Red N.De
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
