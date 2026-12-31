import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def ProLPartModOpenSubgroup : Prop :=
  ∀ (K : Type) [Field K] (l : ℕ), l.Prime → ∀ (y : GK K) (N : Subgroup (GK K)),
    IsOpen (N : Set (GK K)) → ∃ z ∈ closure (Subgroup.zpowers y : Set (GK K)), IsProLElement l z ∧
      ∃ k : ℕ, Nat.Coprime k l ∧ (y ^ k)⁻¹ * z ∈ N

def InertialMemSylowClosure : Prop :=
  ∀ (K : Type) [Field K] (l : ℕ) (D : Datum K) (m : ℕ) (s : ValuationSubring (Cl K)) (ta : GK K),
    IsInertiaSylowGenerator l D m s ta → ∀ z ∈ (D.Km m).fixingSubgroup, InertAt z s → IsProLElement l z →
      ∃ ta', IsInertiaSylowGenerator l D m s ta' ∧ z ∈ closure (Subgroup.zpowers ta' : Set (GK K))

def CharacterTrivialOfConstantValue : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
    ∀ m'' b, m ≤ m'' → 1 ≤ b → ta ^ (Module.finrank K (D.Km m'')).factorial ∈ GLa l D m'' b →
    ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m'' b ∧ Q.coeff n ∈ LevelConstants p l D m'' b) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 → ∀ c, CValAt p D e1 W P Q c →
      ch m'' b (P.eval t / Q.eval t) (ta ^ (Module.finrank K (D.Km m'')).factorial) = 1

end G
end PadicSections

end
