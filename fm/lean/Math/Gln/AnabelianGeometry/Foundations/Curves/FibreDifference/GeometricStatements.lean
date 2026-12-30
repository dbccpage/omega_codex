import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def MovingPointBaseClassExists : Prop :=
  ∀ (p l n : ℕ) (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'], SaVStd k' F' p l n →
    ∀ y₀' : HPlace k' F', ∃ (K₁' : Type) (_ : Field K₁') (_ : Algebra k' K₁'), IsFunField k' K₁' ∧
      ∃ (N₁' m' : ℕ) (Y' : F' →ₐ[k'] K₁') (z' : Fin N₁' → F' →ₐ[k'] K₁') (W₁' : HDiv k' F')
        (ph' : Fin m' → F') (cr' : Fin m' → K₁') (bad' : Finset (HPlace k' K₁')),
        IsOneMovingPointFamily n y₀' Y' z' W₁' ph' cr' bad' ∧ ∃ c₀' : HDiv k' F', c₀'.deg = 0 ∧
        (∀ Φ' : Set (HPlace k' K₁'), Φ'.Finite → ∃ Sg : Set (Pic k' F'), Sg.Finite ∧
          ∀ de ∈ DegreeZeroClasses₂ k' F', de ∉ Sg → ∃ P' ∉ Φ', ClassHasNoGoodReducedPair p l n (MovingDivisorClass c₀' z' W₁' P' + de)) ∧
        {P' | ClassHasNoGoodReducedPair p l n (MovingDivisorClass c₀' z' W₁' P')}.Finite

def MovingPointBaseClassOfParts : Prop := SaVBlockOut → MovingFamilyClassOffLocus → MovingPointBaseClassExists

def TorsionRepresentativesExist : Prop :=
  ∀ (p l n : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], SaVStd k F p l n →
    ∃ (ι : Type) (_ : Finite ι) (Dr : ι → HDiv k F), IsPicTorsionRepresentatives n Dr

def MovingClassesMatch₂ : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
  ∀ (K₁' : Type) [Field K₁'] [Algebra k' K₁'], IsFunField k' K₁' → ∀ (N₁' m' : ℕ)
    (Y' : F' →ₐ[k'] K₁') (z' : Fin N₁' → F' →ₐ[k'] K₁') (W₁' : HDiv k' F') (ph' : Fin m' → F')
    (cr' : Fin m' → K₁') (bad' : Finset (HPlace k' K₁')), IsOneMovingPointFamily n (be y₀) Y' z' W₁' ph' cr' bad' →
  ∀ c₀' : HDiv k' F', c₀'.deg = 0 → ∀ X₀ : WGa k F n, mp X₀ = QuotientAddGroup.mk c₀' →
  ∀ (ι : Type) [Finite ι] (Dr : ι → HDiv k F), IsPicTorsionRepresentatives n Dr →
    ∀ Φ : Set (HPlace k K₁), Φ.Finite → ∃ Φ' : Set (HPlace k' K₁'), Φ'.Finite ∧
      ∀ P' ∉ Φ', ∃ P ∉ Φ, ∃ T, MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T = MovingDivisorClass c₀' z' W₁' P'

def EvalFormFiniteZeros : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
    ∀ s, N.Red s → {P : HPlace k K₁ | MvPolynomial.eval s (EvaluationFormAtPlace Y y g P) = 0}.Finite

def NetSpecializationDataExists : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
  ∀ (K₁' : Type) [Field K₁'] [Algebra k' K₁'], IsFunField k' K₁' → ∀ (N₁' m' : ℕ)
    (Y' : F' →ₐ[k'] K₁') (z' : Fin N₁' → F' →ₐ[k'] K₁') (W₁' : HDiv k' F') (ph' : Fin m' → F')
    (cr' : Fin m' → K₁') (bad' : Finset (HPlace k' K₁')), IsOneMovingPointFamily n (be y₀) Y' z' W₁' ph' cr' bad' →
  ∀ c₀' : HDiv k' F', c₀'.deg = 0 → ∀ X₀ : WGa k F n, mp X₀ = QuotientAddGroup.mk c₀' →
  ∀ (ι : Type) [Finite ι] (Dr : ι → HDiv k F), IsPicTorsionRepresentatives n Dr →
    ∀ T, {P | ¬ ClassHasNoGoodReducedPair p l n (MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T)}.Infinite → ∃ D : E2Data k K₁, BihomogeneousRelationHypotheses D ∧
      D.Red = N.Red ∧ D.De = N.De ∧ D.reducedPolynomial = EvaluationFormAtPlace Y y g ∧
      ∀ P s s', D.Red s → D.Red s' →
        (D.Si P s s' ↔ ClassHasNoGoodReducedPair p l n (MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T + E3t n mp y g s - E3t n mp y g s'))

theorem sa_e3Setup_of (hVB : SaVBlockOut) (hPr : MovingPointBaseClassExists) (hPl : FunFieldHasPlace) (hX : DegreeZeroClassesAttained)
    (hRp : TorsionRepresentativesExist) (hM : MovingClassesMatch₂) (hEv : EvalFormFiniteZeros) (hD : NetSpecializationDataExists) : SaE3Setup := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI
  obtain ⟨hp, hp2, hl, hlp, hn, hpn, hF, hF', hT, -⟩ := id hI
  have hS : SaVStd k F p l n := ⟨hF.1, hF.2.2.1, hF.2.1, hp, hp2, hF.2.2.2, hl, hlp, hn, hpn⟩
  have hS' : SaVStd k' F' p l n := ⟨hF'.1, hF'.2.2.1, hF'.2.1, hp, hp2, hF'.2.2.2, hl, hlp, hn, hpn⟩
  obtain ⟨y₀⟩ := hPl k F hF.2.2.2
  obtain ⟨K₁, _, _, hK, N₁, m, Y, z, W₁, ph, cr, bad, hV, hR, -⟩ := hVB k F p l n hS y₀
  obtain ⟨K₁', _, _, hK', N₁', m', Y', z', W₁', ph', cr', bad', hV', c₀', hc0, hV3, hO2⟩ :=
    hPr p l n k' F' hS' (be y₀)
  obtain ⟨X₀, hX₀⟩ := hX p l n k F k' F' be mp hT c₀' hc0
  obtain ⟨ι, _, Dr, hDr⟩ := hRp p l n k F hS
  refine ⟨K₁, inferInstance, inferInstance, HPlace k' K₁', ι, inferInstance, MovingDivisorClass c₀' z' W₁',
    MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr, fun _ => EvaluationFormAtPlace Y y g, hK, ?_, hV3, hO2, ?_, ?_⟩
  · exact hM p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hR
      K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr
  · intro T s hs
    exact hEv p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hR s hs
  · exact hD p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hR
      K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr

end G
end PadicSections

end
