import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G

def rc1Cnt {p : ℕ} [Fact p.Prime] (F : Polynomial (HE.RatFuncZModClosure p)) (x : HE.RatFuncZModGaloisGroup p) : ℕ :=
  {α | F.eval α = 0 ∧ x α = α}.ncard

def evalCoeffsAt {O : Type} [Field O] (P : Polynomial (Polynomial O)) (t : O) : Polynomial O :=
  P.map (Polynomial.evalRingHom t)

def ConstantsFormRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (a b : E),
    (∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a) → (∃ k, 1 ≤ k ∧ b ^ (p ^ k) = b) →
    (∃ k, 1 ≤ k ∧ (a + b) ^ (p ^ k) = a + b) ∧ (∃ k, 1 ≤ k ∧ (a * b) ^ (p ^ k) = a * b) ∧
    (∃ k, 1 ≤ k ∧ (-a) ^ (p ^ k) = -a)

def ConstantsClosedUnderRoots : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (Q : Polynomial E), Q ≠ 0 →
    (∀ i, ∃ k, 1 ≤ k ∧ Q.coeff i ^ (p ^ k) = Q.coeff i) →
    ∀ γ, Q.eval γ = 0 → ∃ k, 1 ≤ k ∧ γ ^ (p ^ k) = γ

def RootReductionAtValuationRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (W : ValuationSubring E)
    (Γ : Finset E), (∀ γ ∈ Γ, ∃ k, 1 ≤ k ∧ γ ^ (p ^ k) = γ) →
    ∀ F : Polynomial E, F.Monic → F.natDegree = Γ.card → F.Splits →
    (∀ i, W.valuation (F.coeff i - (∏ γ ∈ Γ, (Polynomial.X - Polynomial.C γ)).coeff i) < 1) →
    ∀ (x : E ≃+* E) (n : ℕ), (∀ a, x a ∈ W ↔ a ∈ W) →
    (∀ a ∈ W, W.valuation (x a - a ^ (p ^ n)) < 1) →
    F.map (x : E →+* E) = F →
    {α | F.eval α = 0 ∧ x α = α}.ncard = {γ | γ ∈ Γ ∧ γ ^ (p ^ n) = γ}.ncard

def DatumFieldHasCharP₂ : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : HE.Datum K),
    HE.DensityEvaluationRootConditions p l D → CharP D.Om p

def SeparableSpecializationTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K), CharP D.Om p →
    ∀ (e1 : D.Om → HE.RatFuncZModClosure p), HE.IsConstantFieldEmbedding p D e1 → ∀ t : D.Om, t ∉ HE.algebraicConstants p D →
    ∀ P₀ : Polynomial (Polynomial D.Om), P₀.Monic → (∀ n i, (P₀.coeff n).coeff i ∈ HE.algebraicConstants p D) →
      (bivariateTransport e1 P₀).Separable → (evalCoeffsAt P₀ t).Separable

def LevelsContainConstantsAndParameter : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K), HE.DensityEvaluationRootConditions p l D →
    CharP D.Om p → ∀ m (H : Subgroup (HE.GK K)) (k0 : Set D.Om),
    CIsLevel (p := p) (l := l) D m H k0 → ∀ t ∈ D.Omm m,
    ∃ m' b, H = HE.GLa l D m' b ∧ k0 ⊆ (HE.LevelCompositumField l D m' b : Set D.Om) ∧ t ∈ HE.LevelCompositumField l D m' b ∧
      k0 ⊆ HE.algebraicConstants p D

def RootCountSummedOverFactors : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K), HE.DensityEvaluationRootConditions p l D →
    CharP D.Om p → ∀ m b (P : Polynomial D.Om), P.Monic → (∀ n, P.coeff n ∈ HE.LevelCompositumField l D m b) →
    P.Separable → ∀ i0, (∀ n, P.coeff n ∈ D.R i0) →
    ∃ N, HE.OpenNormalIn (HE.GLa l D m b) N ∧ ∃ f : HE.GK K → ℕ,
      (∀ g ∈ HE.GLa l D m b, ∀ h ∈ HE.GLa l D m b, g⁻¹ * h ∈ N → f g = f h) ∧
      HE.AA D fun u => ∀ g ∈ HE.GLa l D m b, ∀ n, HE.Fr p g u n →
        f g = (HE.EvaluatedRootsInFiniteField p D i0 u P n).ncard

def LocalFixedRootCount : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : HE.Datum K),
    HE.DensityEvaluationRootConditions p l D → CharP D.Om p →
    ∀ (e1 : D.Om → HE.RatFuncZModClosure p), HE.IsConstantFieldEmbedding p D e1 → ∀ t : D.Om, t ∉ HE.algebraicConstants p D →
    ∀ k0 : Set D.Om, k0 ⊆ HE.algebraicConstants p D →
    ∀ P₀ : Polynomial (Polynomial D.Om), P₀.Monic → (∀ n i, (P₀.coeff n).coeff i ∈ k0) →
      (bivariateTransport e1 P₀).Separable → (evalCoeffsAt P₀ t).Separable →
      ∃ i0, (∀ n, (evalCoeffsAt P₀ t).coeff n ∈ D.R i0) ∧
        HE.AA D fun u => ∀ g x n, HE.CPartner p D e1 t k0 g u n x → x ∈ HE.ConstantsFixingSubgroup₂ p D e1 k0 →
          rc1Cnt (bivariateTransport e1 P₀) x = (HE.EvaluatedRootsInFiniteField p D i0 u (evalCoeffsAt P₀ t) n).ncard

end G
end PadicSections

end
