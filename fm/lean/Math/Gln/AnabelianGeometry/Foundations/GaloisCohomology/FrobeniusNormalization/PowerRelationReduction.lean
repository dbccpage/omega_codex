import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.Reduction

noncomputable section

namespace PadicSections
namespace G

def KummerValueAtLinearFactor : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ (t : D.Om) (y : HE.Cl K) (si si' : HE.Cl K → HE.Cl K), HE.IsInverseConstantAutPair p si si' →
      IsTwistedKummerValue p l D io ch t y si si' → ∀ c ∈ HE.algebraicConstants p D,
      ∃ (m' C : ℕ) (U : Set (HE.GK K)), t - c ∈ D.Omm m' ∧ 1 ≤ C ∧ Nat.Coprime C l ∧
        IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
        ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ HE.barPart (K := K) p ⊤ → g ∈ HE.GLa l D m' b →
          ∀ w : HE.Cl K, w ^ (HE.Qb l D b - 1) = y - si' (io c) →
            ch m' b (t - c) g ^ C = si (g w / w) ^ C

def ExistsPairAvoidingFinsets : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (F : Finset G), (∀ a ∈ F, ∀ b ∈ F, a - b ∈ F) →
    ∀ (B1 B2 : Finset G) (d0 : G) (R1 R2 R3 R4 : G → G → Prop),
    (∀ c e e', R1 c e → R1 c e' → e = e') → (∀ e c c', R2 c e → R2 c' e → c = c') →
    (∀ d e e', R3 d e → R3 d e' → e = e') → (∀ d c c', R4 d c → R4 d c' → c = c') →
    B1.card + B2.card + 5 < F.card →
    ∃ c ∈ F, ∃ e ∈ F, c ∉ B1 ∧ e ∉ B2 ∧ ¬ R1 c e ∧ ¬ R2 c e ∧ c - e ≠ d0 ∧
      ¬ R3 (c - e) e ∧ ¬ R4 (c - e) c

def QuotientTwistRelationsOfCount : Prop := KummerValueAtLinearFactor → ExistsPairAvoidingFinsets → QuotientTwistRelations

theorem quotientTwistRelations_of_value_of_count (ha : KummerValueAtLinearFactor) (hb : ExistsPairAvoidingFinsets) (hc : QuotientTwistRelationsOfCount) :
    QuotientTwistRelations := hc ha hb

end G
end PadicSections
