import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G

open Classical in
def chosenRootOfOrderPred {p : ℕ} [Fact p.Prime] (Q : ℕ) (β : HE.RatFuncZModClosure p) : HE.RatFuncZModClosure p :=
  if h : ∃ w : HE.RatFuncZModClosure p, w ^ (Q - 1) = β then h.choose else 0

open Classical in
def rc2Inv {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K} (l b : ℕ)
    (e1 : D.Om → HE.RatFuncZModClosure p) (z : HE.RatFuncZModClosure p) : (HE.rootsField D.Om l b)ˣ :=
  if h : ∃ r : (HE.rootsField D.Om l b)ˣ, e1 ((r : HE.rootsField D.Om l b) : D.Om) = z then
    h.choose else 1

def rootCharacterSum {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (l : ℕ) (D : HE.Datum K) (b : ℕ)
    (e1 : D.Om → HE.RatFuncZModClosure p) (P₀ Bp : Polynomial (Polynomial D.Om))
    (om : (HE.rootsField D.Om l b)ˣ →* ℂˣ) (e : ℕ) (x : HE.RatFuncZModGaloisGroup p) : ℂ :=
  ∑ᶠ α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α},
    ((om (rc2Inv l b e1 ((x ^ e) (chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α)) /
      chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α))) : ℂˣ) : ℂ)

def Rc2Indep : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b →
    ∀ P₀ Bp : Polynomial (Polynomial D.Om), P₀.Monic →
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) →
      (bivariateTransport e1 P₀).Separable → (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) →
    ∀ om : (HE.rootsField D.Om l b)ˣ →* ℂˣ,
    ∀ x ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b), ∀ e, 1 ≤ e →
    ∀ w : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p, (∀ α, (bivariateTransport e1 P₀).eval α = 0 →
        w α ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α) →
    ∀ zf : HE.RatFuncZModClosure p → (HE.rootsField D.Om l b)ˣ,
      (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (x ^ e) α = α →
        e1 ((zf α : HE.rootsField D.Om l b) : D.Om) = (x ^ e) (w α) / w α) →
      rootCharacterSum l D b e1 P₀ Bp om e x =
        ∑ᶠ α ∈ {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α}, ((om (zf α) : ℂˣ) : ℂ)

def Rc2Loc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (l : ℕ) (D : HE.Datum K) (b : ℕ)
    (e1 : D.Om → HE.RatFuncZModClosure p) (P₀ Bp : Polynomial (Polynomial D.Om))
    (om : (HE.rootsField D.Om l b)ˣ →* ℂˣ) (e : ℕ), P₀.Monic → (bivariateTransport e1 P₀).Separable →
    ∀ x : HE.RatFuncZModGaloisGroup p, ∃ U : Set (HE.RatFuncZModGaloisGroup p), IsOpen U ∧ x ∈ U ∧
      ∀ x' ∈ U, rootCharacterSum l D b e1 P₀ Bp om e x' = rootCharacterSum l D b e1 P₀ Bp om e x

def Rc2Part : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → 1 ≤ b →
    ∀ P₀ Bp : Polynomial (Polynomial D.Om), P₀.Monic →
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m' b ∧ (Bp.coeff n).coeff i ∈ HE.LevelConstants p l D m' b) →
      (bivariateTransport e1 P₀).Separable → (∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0) →
    ∀ om : (HE.rootsField D.Om l b)ˣ →* ℂˣ,
      ∃ N, HE.OpenNormalIn (HE.GLa l D m' b) N ∧ ∃ Th : HE.GK K → ℂ,
        HE.DiffChar (HE.GLa l D m' b) N Th ∧
        ∃ S : Set (ValuationSubring K), S.Finite ∧
        ∀ g x, g ∈ HE.GLa l D m' b → x ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) →
        ∀ u ∈ D.PL, HE.below u ∉ S → ∀ n, HE.CPartner p D e1 t (HE.LevelConstants p l D m' b) g u n x →
        ∀ e, HE.IsFactorialSplittingExponent p P₀.natDegree (HE.Qb l D b) e →
          Th g = rootCharacterSum l D b e1 P₀ Bp om e x

def Rc2Sub : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p)
    (t : D.Om) (m' b : ℕ), ∀ q ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b,
      q.1 ∈ HE.GLa l D m' b ∧ q.2 ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b)

end G
end PadicSections

end
