import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.CuttingPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

open Classical in
open Classical in
def IndexBihomogeneousPolynomials : Prop :=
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
    ∀ T, ∃ Bad₀ : Set (HPlace k K₁), Bad₀.Finite ∧ ∀ Z ∈ ReducedPairIndices n mp y₀ c₀',
      ∃ HZ : Finset (MvPolynomial (Fin 3 ⊕ Fin 3) K₁), (∀ h ∈ HZ, IsBihomogeneousForm h) ∧
        ∀ P ∉ Bad₀, SupportsOffSet (PlacesBelowPoint Y z P) Z →
          (∀ h ∈ HZ, E2RedAt P h (ReductionAtPlace P h)) ∧
          ∀ s s', N.Red s → N.Red s' →
            (IndexConditionAt p l n Y z W₁ Dr T y g (B₀ + W) P Z s s' ↔ ∀ h ∈ HZ, MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h) = 0)

def IndexAtAlmostEveryPlace : Prop :=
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
    ∀ T, {P | ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval s (EvaluationFormAtPlace Y y g P) ≠ 0 →
      (ClassHasNoGoodReducedPair p l n (MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T + E3t n mp y g s - E3t n mp y g s') ↔
        ∀ Z ∈ ReducedPairIndices n mp y₀ c₀', SupportsOffSet (PlacesBelowPoint Y z P) Z → IndexConditionAt p l n Y z W₁ Dr T y g (B₀ + W) P Z s s')}.Finite

def IndexMeetsMovingPointsFinitely : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
    ∀ Z : HDiv k F × HDiv k F × HDiv k F, {P | ¬ SupportsOffSet (PlacesBelowPoint Y z P) Z}.Finite

theorem sa_bihomPolynomialsCutOut_of (h1 : IndexBihomogeneousPolynomials) (h2 : IndexAtAlmostEveryPlace) (hf : IndexMeetsMovingPointsFinitely) : BihomogeneousCutPolynomials := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
    K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr T
  obtain ⟨Bad₀, hB0, hC⟩ := h1 p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad
    hV hRl K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr T
  have hC2 := h2 p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad
    hV hRl K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr T
  have hF := hf p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
  choose HZ hHb hHZ using hC
  refine ⟨{h | ∃ Zi, ∃ hZ : Zi ∈ ReducedPairIndices n mp y₀ c₀', h ∈ HZ Zi hZ},
    fun P => {h | P ∉ Bad₀ ∧ ∃ Zi, ∃ hZ : Zi ∈ ReducedPairIndices n mp y₀ c₀', SupportsOffSet (PlacesBelowPoint Y z P) Zi ∧ h ∈ HZ Zi hZ},
    fun P h => ReductionAtPlace P h, ?_, ?_, ?_, ?_, ?_⟩
  · rintro h ⟨Zi, hZ, hh⟩
    exact hHb Zi hZ h hh
  · rintro P h ⟨-, Zi, hZ, -, hh⟩
    exact ⟨Zi, hZ, hh⟩
  · rintro P h ⟨hP, Zi, hZ, hoff, hh⟩
    exact (hHZ Zi hZ P hP hoff).1 h hh
  · rintro h ⟨Zi, hZ, hh⟩
    refine (hB0.union (hF Zi)).subset ?_
    intro P hP
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hP ⟨hc.1, Zi, hZ, hc.2, hh⟩
  · refine (hC2.union hB0).subset ?_
    intro P hP
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    obtain ⟨hc2, hPB⟩ := hc
    apply hP
    intro s s' hs hs' he
    rw [hc2 s s' hs hs' he]
    constructor
    · rintro hall h ⟨-, Zi, hZ, hoff, hh⟩
      exact ((hHZ Zi hZ P hPB hoff).2 s s' hs hs').mp (hall Zi hZ hoff) h hh
    · intro hall Zi hZ hoff
      exact ((hHZ Zi hZ P hPB hoff).2 s s' hs hs').mpr
        (fun h hh => hall h ⟨hPB, Zi, hZ, hoff, hh⟩)

end G
end PadicSections

end
