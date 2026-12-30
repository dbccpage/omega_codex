import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace HE

def CorrespondenceConjInvariant : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (t : D.Om)
    (H : Subgroup (GK K)) (k0 : Set D.Om) (g : GK K) (x c : RatFuncZModGaloisGroup p),
    (g, x) ∈ PartnerPairLimitSet p D e1 t H k0 → c ∈ ConstantsFixingSubgroup₂ p D e1 k0 → (g, c * x * c⁻¹) ∈ PartnerPairLimitSet p D e1 t H k0

def LevelConstantsFinite : Prop :=
  ∀ (K : Type) [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p] (D : Datum K), DensityEvaluationRootConditions p l D →
    ∀ m b, (LevelConstants p l D m b).Finite

def FrobeniusActsOnConstantsByPower : Prop :=
  ∀ (E : Type) [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (x : GK E)
    (W : ValuationSubring (Cl E)) (n : ℕ), Fr p x W n → ∀ c ∈ kSet (K := E) p, x c = c ^ (p ^ n)

def FiniteConstantsEmbeddingExtends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Set (RatFuncZModClosure p)), E.Finite → E ⊆ kSet (K := RatFunc (ZMod p)) p →
    (1 : RatFuncZModClosure p) ∈ E → (∀ x ∈ E, ∀ y ∈ E, x + y ∈ E ∧ x * y ∈ E) →
    ∀ ψ : RatFuncZModClosure p → RatFuncZModClosure p, Set.InjOn ψ E → Set.MapsTo ψ E (kSet (K := RatFunc (ZMod p)) p) →
      ψ 1 = 1 → (∀ x ∈ E, ∀ y ∈ E, ψ (x + y) = ψ x + ψ y ∧ ψ (x * y) = ψ x * ψ y) →
      ∃ σ : RatFuncZModGaloisGroup p, ∀ e ∈ E, σ e = ψ e

def PartnerPairsLiftToHigherLevel : Prop :=
  ∀ (K : Type) [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p] (D : Datum K), DensityEvaluationRootConditions p l D →
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ e1, IsConstantFieldEmbedding p D e1 → ∀ (t : D.Om) (m' b m'' b' : ℕ), m' ≤ m'' → b ≤ b' →
    ∀ S : Set (ValuationSubring K), S.Finite → ∃ S' : Set (ValuationSubring K), S'.Finite ∧
      ∀ (g : GK K) (x : RatFuncZModGaloisGroup p), g ∈ GLa l D m'' b' → x ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m' b) →
        (∃ u ∈ D.PL, below u ∉ S' ∧ ∃ n, CPartner p D e1 t (LevelConstants p l D m' b) g u n x) →
        ∃ c ∈ LevelConstantsFixingSubgroup p l D e1 m' b, ∃ y : RatFuncZModGaloisGroup p, x = c * y * c⁻¹ ∧
          y ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m'' b') ∧
          ∃ u ∈ D.PL, below u ∉ S ∧ ∃ n, CPartner p D e1 t (LevelConstants p l D m'' b') g u n y

end HE
end G
end PadicSections

end
