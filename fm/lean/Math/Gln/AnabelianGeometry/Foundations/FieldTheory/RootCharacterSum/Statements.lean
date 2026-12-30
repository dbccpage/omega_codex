import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs

noncomputable section

namespace PadicSections
namespace G

def specializeCoeffsAt {F : Type} [Field F] (t : F) (P : Polynomial (Polynomial F)) : Polynomial F :=
  P.map (Polynomial.evalRingHom t)

def Rc2Fac : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b →
    ∀ P₀ Bp : Polynomial (Polynomial D.Om), P₀.Monic →
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) →
      (bivariateTransport e1 P₀).Separable → (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) →
    (specializeCoeffsAt t P₀).Separable ∧
    ∃ (k : ℕ) (Pf : Fin k → Polynomial D.Om),
      (∀ j, HE.GoodPoly D (HE.LevelCompositumField l D m' b) (Pf j)) ∧ (∏ j, Pf j) = specializeCoeffsAt t P₀ ∧
      (∀ j, ∃ B' : Polynomial (HE.LevelCompositumField l D m' b), specializeCoeffsAt t Bp = B'.map (HE.LevelCompositumField l D m' b).subtype ∧
        ∀ P' : Polynomial (HE.LevelCompositumField l D m' b), Pf j = P'.map (HE.LevelCompositumField l D m' b).subtype → IsCoprime P' B') ∧
      (∀ j, (Pf j).natDegree ≤ P₀.natDegree)

def Rc2Red : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b →
    ∀ P₀ Bp : Polynomial (Polynomial D.Om), P₀.Monic →
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) →
      (bivariateTransport e1 P₀).Separable → (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) →
    ∀ om : (HE.rootsField D.Om l b)ˣ →* ℂˣ,
    ∀ i, t ∈ D.R i → (∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i) →
    ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ g x, g ∈ HE.GLa l D m' b → x ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) →
      ∀ u ∈ D.PL, HE.below u ∉ S → ∀ n, HE.CPartner p D e1 t (HE.LevelConstants p l D m' b) g u n x →
      ∀ e, 1 ≤ e → ∃ z : HE.Cl K → (HE.rootsField D.Om l b)ˣ,
        (∀ y ∈ HE.EvaluatedRootsInFiniteField p D i u (specializeCoeffsAt t P₀) (n * e),
          D.ev i u ((z y : HE.rootsField D.Om l b) : D.Om) =
            ((HE.evPoly D i u (specializeCoeffsAt t Bp)).eval y) ^ ((p ^ (n * e) - 1) / (HE.Qb l D b - 1))) ∧
        rootCharacterSum l D b e1 P₀ Bp om e x =
          ∑ᶠ y ∈ HE.EvaluatedRootsInFiniteField p D i u (specializeCoeffsAt t P₀) (n * e), ((om (z y) : ℂˣ) : ℂ)

def Rc2Split : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K), HE.EvAx p D →
  ∀ (k : ℕ) (Pf : Fin k → Polynomial D.Om) (P : Polynomial D.Om), (∏ j, Pf j) = P → P.Separable →
  ∀ i, (∀ j n, (Pf j).coeff n ∈ D.R i) →
  HE.AA D fun u => ∀ N', 1 ≤ N' → ∀ f : HE.Cl K → ℂ,
    ∑ j, ∑ᶠ y ∈ HE.EvaluatedRootsInFiniteField p D i u (Pf j) N', f y = ∑ᶠ y ∈ HE.EvaluatedRootsInFiniteField p D i u P N', f y

end G
end PadicSections

end
