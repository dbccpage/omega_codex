import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.HurwitzGeneratorsByDegree

noncomputable section

namespace PadicSections
namespace G

open B

def IsIndependentModPowers {F : Type} [Field F] (l : ℕ) {m : ℕ} (f : Fin m → Fˣ) : Prop :=
  ∀ c : Fin m → ℕ, (∏ i, f i ^ c i) ∈ twPow F l → ∀ i, l ∣ c i

def SpansDivisibleFunctionsModPowers (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (l : ℕ) {m : ℕ}
    (f : Fin m → Fˣ) : Prop :=
  ∀ h : Fˣ, (∃ D : HDiv K F, IsDivOf K F (h : F) D ∧ ∀ V, (l : ℤ) ∣ D V) →
    ∃ c : Fin m → ℕ, h * (∏ i, f i ^ c i) ∈ twPow F l

def KummerBasisPicTorsion : Prop :=
  UltralimitFunctionField.PicAll → ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ),
    IsAlgClosed K → p.Prime → CharP K p → l.Prime → l ≠ p →
    IsFunField K F → IsGenus K F g →
    ∃ f : Fin (2 * g.toNat) → Fˣ, (∀ i, ∃ D : HDiv K F, IsDivOf K F (f i : F) D ∧ ∀ V, (l : ℤ) ∣ D V) ∧
      IsIndependentModPowers l f ∧ SpansDivisibleFunctionsModPowers K l f

def KummerDegreeOfIndependent : Prop :=
  ∀ (L M : Type) [Field L] [Field M] [Algebra L M] (l : ℕ), l.Prime →
  ∀ (N : IntermediateField L M) (ζ : N), IsPrimitiveRoot ζ l →
  ∀ (m : ℕ) (y : Fin m → M) (f : Fin m → Nˣ), (∀ i, y i ^ l = ((f i : N) : M)) →
    IsIndependentModPowers l f → N.relfinrank (kummerLayer N y m) = l ^ m

def KummerRootsGenerateUnramifiedLayer : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ (m : ℕ) (f : Fin m → Nˣ), (∀ i, HasDivisibleDivisor (k₁ := k₁) l N (f i)) →
    IsIndependentModPowers l f →
    (letI := (grdOneIota (k₁ := k₁) N).toAlgebra; SpansDivisibleFunctionsModPowers k₁ l f) →
    ∃ y : Fin m → twT k₁ L A l (Set.range S), (∀ i, y i ^ l = ((f i : N) : twT k₁ L A l (Set.range S))) ∧
      kummerLayer N y m = IntermediateField.fixedField (grdOneH0 (l := l) N)

theorem unramified_layer_generators_of_basis_of_degree_of_roots (hP : KummerBasisPicTorsion) (hK : KummerDegreeOfIndependent) (hT : KummerRootsGenerateUnramifiedLayer) :
    KummerCoverGeneratorsDegree := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hCu hGr O hO hIn N hN gN hgN
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq' rfl
  have hFN : IsFunField k₁ N := isFunField_of_finiteDimensional₅ (k := k₁) (F := L) hCu.1
  obtain ⟨f, hfd, hind, hspan⟩ := hP hPic k₁ N p l gN ‹IsAlgClosed k₁› hp ‹CharP k₁ p› hl hpl.symm hFN hgN
  obtain ⟨y, hy, htop⟩ := hT hPic p l n g hp hl hpl k₁ L A hs S hCu hGr O hO hIn N hN _ f hfd hind hspan
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  haveI : NeZero (l : k₁) := ⟨hlk⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k₁ l
  have hζ : IsPrimitiveRoot (algebraMap k₁ N ζ0) l := hζ0.map_of_injective (algebraMap k₁ N).injective
  exact ⟨y, f, hy, hfd, hK L _ l hl N _ hζ _ y f hy hind, htop⟩

end G
end PadicSections
