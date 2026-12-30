import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.RelationData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.ZeroSetStatement
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def NetPairLocusClosed : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∀ c ∈ DegreeZeroClasses₂ k' F', ∃ T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k), (∀ h ∈ T, IsBihomogeneousForm h) ∧
      ∀ s s', N.Red s → N.Red s' →
        (ClassHasNoGoodReducedPair p l n (c + E3t n mp y g s - E3t n mp y g s') ↔
          ∀ h ∈ T, MvPolynomial.eval (Sum.elim s s') h = 0)

def NetPairLocusNoPrimeComponent : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∀ c ∈ DegreeZeroClasses₂ k' F', ¬ ClassHasNoGoodReducedPair p l n c →
      ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm H → Irreducible H →
        ¬ H ∣ MvPolynomial.rename Sum.inl N.De * MvPolynomial.rename Sum.inr N.De →
        ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval (Sum.elim s s') H = 0 →
          ClassHasNoGoodReducedPair p l n (c + E3t n mp y g s - E3t n mp y g s')

def NetPairNoPrimeComponentOfPoly : Prop :=
  BihomogeneousCriterion → (∀ (k : Type) [Field k] [IsAlgClosed k], BihomogFormFacts k ∧ HomogeneousEvalSmul k) → NetPairLocusNoPrimeComponent

def NetPairLocusClosedOfPoly : Prop := BihomogeneousCriterion → NetPairLocusClosed

def MovingClassDegreeZero₂ : Prop :=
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
    ∀ P T, MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T ∈ DegreeZeroClasses₂ k' F'

def EvalFormReducesNonzero : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
    (NetEvaluationForm Y y g).IsHomogeneous 1 ∧
      {P | ¬ (E2RedAt P (NetEvaluationForm Y y g) (EvaluationFormAtPlace Y y g P) ∧ EvaluationFormAtPlace Y y g P ≠ 0)}.Finite

def BihomogeneousCutPolynomials : Prop :=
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
    ∀ T, ∃ (HH : Set (MvPolynomial (Fin 3 ⊕ Fin 3) K₁))
      (RegularFormsAtPlace : HPlace k K₁ → Set (MvPolynomial (Fin 3 ⊕ Fin 3) K₁))
      (red : HPlace k K₁ → MvPolynomial (Fin 3 ⊕ Fin 3) K₁ → MvPolynomial (Fin 3 ⊕ Fin 3) k),
      (∀ h ∈ HH, IsBihomogeneousForm h) ∧ (∀ P, RegularFormsAtPlace P ⊆ HH) ∧ (∀ P, ∀ h ∈ RegularFormsAtPlace P, E2RedAt P h (red P h)) ∧
      (∀ h ∈ HH, {P | h ∉ RegularFormsAtPlace P}.Finite) ∧
      {P | ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval s (EvaluationFormAtPlace Y y g P) ≠ 0 →
        (ClassHasNoGoodReducedPair p l n (MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T + E3t n mp y g s - E3t n mp y g s') ↔
          ∀ h ∈ RegularFormsAtPlace P, MvPolynomial.eval (Sum.elim s s') (red P h) = 0)}.Finite

theorem sa_existsBihomData_of (hR : NetReducedOfDenominator) (hC : NetPairLocusClosed) (hN : NetPairLocusNoPrimeComponent) (hA : MovingClassDegreeZero₂) (hE : EvalFormReducesNonzero)
    (hX : BihomogeneousCutPolynomials) : NetSpecializationDataExists := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
    K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr T hT
  obtain ⟨HH, RegularFormsAtPlace, red, hb, hs, hr, ha, hcut⟩ := hX p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK
    N₁ m y₀ Y z W₁ ph cr bad hV hRl K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr T
  obtain ⟨hlin, haa⟩ := hE p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
  have hA0 := hA p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
    K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr
  obtain ⟨d, -, hd⟩ := N.Form_homogeneous_degree
  refine ⟨⟨N.Red, N.De, HH, RegularFormsAtPlace, red, NetEvaluationForm Y y g, EvaluationFormAtPlace Y y g,
    fun P s s' => ClassHasNoGoodReducedPair p l n (MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T + E3t n mp y g s - E3t n mp y g s')⟩,
    ⟨N.Form_irreducible.ne_zero, ⟨d, hd⟩, hR k N, hb, hs, hr, ha, hlin, haa, fun P => ?_, hcut, ?_⟩,
    rfl, rfl, rfl, fun P s s' _ _ => Iff.rfl⟩
  · obtain ⟨T', hT', hTs⟩ := hC p l n k F k' F' be mp y Z B₀ g W N φ hI _ (hA0 P T)
    exact ⟨T', hT', hTs⟩
  · refine hT.mono ?_
    intro P hP
    refine ⟨fun s _ hss => hP ?_, ?_⟩
    · simpa using hss
    · exact hN p l n k F k' F' be mp y Z B₀ g W N φ hI _ (hA0 P T) hP

end G
end PadicSections

end
