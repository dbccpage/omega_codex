import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)

def algebraicConstants : Set D.Om := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

def IsEquivariantConstantEmbedding (io : D.Om → Cl K) : Prop :=
  Set.InjOn io (algebraicConstants p D) ∧ Set.MapsTo io (algebraicConstants p D) (kSet (K := K) p) ∧ io 1 = 1 ∧
  (∀ x ∈ algebraicConstants p D, ∀ y ∈ algebraicConstants p D, io (x + y) = io x + io y ∧ io (x * y) = io x * io y) ∧
  ∀ (g : GK K), ∀ x ∈ algebraicConstants p D, io (g • x) = g (io x)

def IsFiniteOrderGaloisCharacter (io : D.Om → Cl K) (m b : ℕ) (be : D.Om) (f : GK K → Cl K) : Prop :=
  (∀ g ∈ GLa l D m b, ∀ h ∈ GLa l D m b, f (g * h) = f g * f h) ∧
  (∃ N, OpenNormalIn (GLa l D m b) N ∧ ∀ g ∈ N, f g = 1) ∧
  (∀ g ∈ GLa l D m b, f g ^ (Qb l D b - 1) = 1) ∧
  ∀ i, be ∈ D.R i → (∀ z ∈ rootsField D.Om l b, z ∈ D.R i) → AA D fun u =>
    ∀ ph ∈ GLa l D m b, ∀ n, Fr p ph u n → ∀ z ∈ rootsField D.Om l b,
      D.ev i u z = (D.ev i u be) ^ ((p ^ n - 1) / (Qb l D b - 1)) → f ph = io z

def EmbeddingWithCharacters (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) : Prop :=
  IsEquivariantConstantEmbedding p D io ∧
  (∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → IsFiniteOrderGaloisCharacter p l D io m b be (ch m b be)) ∧
  (∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, ∀ ga ∈ LevelCompositumField l D m b, be ≠ 0 → ga ≠ 0 →
    ∀ g ∈ GLa l D m b, ch m b (be * ga) g = ch m b be g * ch m b ga g) ∧
  (∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → ∀ (s : GK K), ∀ g ∈ GLa l D m b,
    ch m b (s • be) (s * g * s⁻¹) = s (ch m b be g)) ∧
  (∀ m b m' b', 1 ≤ b → m ≤ m' → b ≤ b' → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → ∀ g ∈ GLa l D m' b',
    ch m' b' be g ^ ((Qb l D b' - 1) / (Qb l D b - 1)) = ch m b be g) ∧
  (∀ m b, 1 ≤ b → ∀ c ∈ LevelCompositumField l D m b, c ∈ algebraicConstants p D → c ≠ 0 → ∀ g ∈ GLa l D m b,
    ∀ w : Cl K, w ^ (Qb l D b - 1) = io c → ch m b c g = g w / w)

def KummerClassVanishes (m : ℕ) (x : D.Om) : Prop :=
  ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, InKummerKernel p l D m x g

def P0 (m : ℕ) (t : D.Om) : Prop :=
  KummerClassVanishes p l D m t ∨ KummerClassVanishes p l D m (t - 1) ∨ KummerClassVanishes p l D m ((t - 1) / t)

def mapCoefficients₂ (j : D.Om → Cl K) (P : Polynomial D.Om) : Polynomial (Cl K) :=
  ∑ n ∈ P.support, Polynomial.monomial n (j (P.coeff n))

def IsInverseConstantAutPair (si si' : Cl K → Cl K) : Prop :=
  Set.MapsTo si (kSet (K := K) p) (kSet (K := K) p) ∧
  Set.MapsTo si' (kSet (K := K) p) (kSet (K := K) p) ∧
  (∀ x ∈ kSet (K := K) p, si (si' x) = x ∧ si' (si x) = x) ∧ si 1 = 1 ∧
  ∀ x ∈ kSet (K := K) p, ∀ y ∈ kSet (K := K) p, si (x + y) = si x + si y ∧ si (x * y) = si x * si y

def GOut (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) : Prop :=
  ∃ (y : Cl K) (si si' : Cl K → Cl K), y ∉ kSet (K := K) p ∧ IsInverseConstantAutPair p si si' ∧
    ∀ (P Q : Polynomial D.Om), (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
      P ≠ 0 → Q ≠ 0 →
      ∃ (m' C : ℕ) (U : Set (GK K)), P.eval t / Q.eval t ∈ D.Omm m' ∧ 1 ≤ C ∧ Nat.Coprime C l ∧
        IsOpen U ∧ (1 : GK K) ∈ U ∧
        ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m' b →
          ∀ w : Cl K, w ^ (Qb l D b - 1) =
              (mapCoefficients₂ D (si' ∘ io) P).eval y / (mapCoefficients₂ D (si' ∘ io) Q).eval y →
            ch m' b (P.eval t / Q.eval t) g ^ C = si (g w / w) ^ C

end HE

def BlockK : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∃ io ch, HE.EmbeddingWithCharacters p l D io ch

def BlockCG : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t

def BlockP : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    HE.HasStableValuationRing D ∨ HE.DegreeCondition p l D

theorem e0_of_blocks (hK : BlockK) (hCG : BlockCG) (hP : BlockP) : E0 := by
  intro hC hN hH h0 p l hp hl hpl ka K _ _ _ _ _ hK' D hR
  obtain ⟨io, ch, hKo⟩ := hK p l hp hl hpl ka K hK' D hR
  exact hP p l hp hl hpl ka K hK' D hR io ch hKo
    (hCG hC hN hH h0 p l hp hl hpl ka K hK' D hR io ch hKo)

end G
end PadicSections
