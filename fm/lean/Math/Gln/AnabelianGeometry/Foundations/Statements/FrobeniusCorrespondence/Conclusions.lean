import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProRElements
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

def CorrespondenceFibre₂ {A B : Type} (CC : Set (A × B)) (g : A) : Set B := {x | (g, x) ∈ CC}

set_option linter.unusedVariables false in
def ConstantsEmbeddingClause (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  IsConstantFieldEmbedding p D e1

set_option linter.unusedVariables false in
def CoDat (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (MD.CC = {q | ((q.1 : GK K), q.2) ∈ PartnerPairLimitSetLevelZero p D e1 t m} ∧ IsGoodCorrespondenceDatum MD ∧
    (∀ g : (D.Km m).fixingSubgroup, CDegIs p (g : GK K) (MD.deg' g)) ∧ (∀ x, CDegIs p x (MD.deg x)) ∧
    HasVirtualCharForPrimes MD {r | r.Prime ∧ r ≠ l ∧ ∃ b, 1 ≤ b ∧ r ∣ Qb l D b - 1})

set_option linter.unusedVariables false in
def CoBasic (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (∀ m' b, m ≤ m' → IsClosed (PartnerPairLimitSetOfLevel p l D e1 t m' b) ∧
    (∀ g ∈ GLa l D m' b, ∃ x, (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) ∧
    (∀ g x, (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b → ∀ c ∈ GLa l D m' b,
      (c * g * c⁻¹, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) ∧
    (∀ g x, (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b → ∀ c ∈ LevelConstantsFixingSubgroup p l D e1 m' b,
      (g, c * x * c⁻¹) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) ∧
    (∀ g x g₁ x₁ (a : ProfiniteInteger), (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b → IsProfinitePow g a g₁ → IsProfinitePow x a x₁ →
      (g₁, x₁) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b))

set_option linter.unusedVariables false in
def CoConj0 (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (∀ m' b, m ≤ m' → ∀ g ∈ GLa l D m' b, ∀ x, x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) g ↔
    ∃ c : RatFuncZModGaloisGroup p, ∃ y ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g, x = c * y * c⁻¹)

set_option linter.unusedVariables false in
def CoLev (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (∀ m' b m'' b', m ≤ m' → m' ≤ m'' → b ≤ b' →
    PartnerPairLimitSetOfLevel p l D e1 t m'' b' ⊆ PartnerPairLimitSetOfLevel p l D e1 t m' b ∧
    ∀ g ∈ GLa l D m'' b', ∀ x, x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g ↔
      ∃ c ∈ LevelConstantsFixingSubgroup p l D e1 m' b, ∃ y ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m'' b') g, x = c * y * c⁻¹) ∧
  (∀ m' b, m ≤ m' → PartnerPairLimitSetOfLevel p l D e1 t m' b ⊆ PartnerPairLimitSetLevelZero p D e1 t m)

set_option linter.unusedVariables false in
def InducedCharacterClause (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (∀ m' b, m ≤ m' → 1 ≤ b → ∀ g ∈ GLa l D m' b, IsProLElement l g →
    g ∈ barPart (K := K) p (GLa l D m' b) →
    ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g, ∀ x' ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g,
    ∀ (hx : x ∈ LevelConstantsFixingSubgroup p l D e1 m' b) (hx' : x' ∈ LevelConstantsFixingSubgroup p l D e1 m' b)
      (M : Subgroup (LevelConstantsFixingSubgroup p l D e1 m' b)) [M.Normal], IsOpen (M : Set (LevelConstantsFixingSubgroup p l D e1 m' b)) →
    ∀ ψ : Subgroup.zpowers (QuotientGroup.mk ⟨x, hx⟩ : LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) →* ℂˣ,
      (∀ z, ψ z ^ (Qb l D b - 1) = 1) →
      inducedCharacterFromCyclic (QuotientGroup.mk ⟨x, hx⟩ : LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) ψ (QuotientGroup.mk ⟨x, hx⟩) =
        inducedCharacterFromCyclic (QuotientGroup.mk ⟨x, hx⟩ : LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) ψ (QuotientGroup.mk ⟨x', hx'⟩))

set_option linter.unusedVariables false in
def OneClassPerLevelClause (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (∀ m' b, m ≤ m' → ∀ g ∈ GLa l D m' b,
    ((IsProLElement l g ∧ g ∈ barPart (K := K) p (GLa l D m' b)) ∨
      (∃ r v : ℕ, r.Prime ∧ r ≠ p ∧ IsProLElement r g ∧ ∀ a : ProfiniteInteger, CDegIs p g a →
        ∀ (j : ℕ) (n : ℕ+), (n : ℕ) = r ^ (j + v + 1) → ((r ^ j : ℕ) : ZMod n) * ProfiniteInteger.res a n ≠ 0) ∨
      (∃ d : ℕ, 0 < d ∧ CDegIs p g (ProfiniteInteger.ofNat d))) →
    ∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g, ∀ x' ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g,
      ∃ c ∈ LevelConstantsFixingSubgroup p l D e1 m' b, x' = c * x * c⁻¹)

set_option linter.unusedVariables false in
def CoStar (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  (∀ m' b, m ≤ m' → 1 ≤ b → ∀ g x, (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
    ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 →
      ∀ w : RatFuncZModClosure p, w ≠ 0 → w ^ (Qb l D b - 1) = (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) →
      ∃ z ∈ algebraicConstants p D, e1 z = x w / w ∧ ch m' b (P.eval t / Q.eval t) g = io z)

def IsCorrespondenceDatum (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)) : Prop :=
  ConstantsEmbeddingClause p D io ch t m e1 MD ∧
  CoDat p l D io ch t m e1 MD ∧
  CoBasic p l D io ch t m e1 MD ∧
  CoConj0 p l D io ch t m e1 MD ∧
  CoLev p l D io ch t m e1 MD ∧
  InducedCharacterClause p l D io ch t m e1 MD ∧
  OneClassPerLevelClause p l D io ch t m e1 MD ∧
  CoStar p l D io ch t m e1 MD

def HasCorrespondenceDatum (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ) : Prop :=
  ∃ (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)), IsCorrespondenceDatum p l D io ch t m e1 MD

def IsInertiaSylowGenerator (m : ℕ) (s : ValuationSubring (Cl K)) (ta : GK K) : Prop :=
  ta ∈ (D.Km m).fixingSubgroup ∧ InertAt ta s ∧ IsProLElement l ta ∧
  ∀ y ∈ (D.Km m).fixingSubgroup, InertAt y s → IsProLElement l y →
    ∃ c ∈ (D.Km m).fixingSubgroup, InertAt c s ∧
      c * y * c⁻¹ ∈ closure (Subgroup.zpowers ta : Set (GK K))

def COneLPart {E : Type} [Field E] (z z' : E) : Prop := ∃ k : ℕ, Nat.Coprime k l ∧ (z / z') ^ k = 1

def CKeeps {E : Type} [Field E] (g : GK E) (W : ValuationSubring (Cl E)) : Prop :=
  ∀ a, g a ∈ W ↔ a ∈ W

def CValAt (e1 : D.Om → RatFuncZModClosure p) (W : ValuationSubring (RatFuncZModClosure p)) (P Q : Polynomial D.Om)
    (c : RatFuncZModClosure p) : Prop :=
  c ∈ kSet (K := RatFunc (ZMod p)) p ∧ c ≠ 0 ∧
    W.valuation ((cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) - c) < 1

def CSameK (e1 : D.Om → RatFuncZModClosure p) (W W' : ValuationSubring (RatFuncZModClosure p)) : Prop :=
  ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
    (cMapE1 p D e1 Q).eval (cX p) ≠ 0 →
    ((cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) ∈ W ↔
      (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) ∈ W')

def CServes (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m : ℕ) (ta : GK K) (W : ValuationSubring (RatFuncZModClosure p)) :
    Prop :=
  ∃ x : RatFuncZModGaloisGroup p, x ≠ 1 ∧ InertAt x W ∧ (ta, x) ∈ PartnerPairLimitSetLevelZero p D e1 t m ∧
    ∀ m' b, m ≤ m' → ∃ e : ℕ, 1 ≤ e ∧ (ta ^ e, x ^ e) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b

def PlacesMeetInOnePlace (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m : ℕ) : Prop :=
  ∀ s ta W s' ta' W', IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
    IsInertiaSylowGenerator l D m s' ta' → CServes p l D e1 t m ta' W' → CSameK p D e1 W W'

def InertiaSylowAlternative (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) : Prop :=
  (∀ s ta, IsInertiaSylowGenerator l D m s ta →
    ((∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x = 1) ∧
      ∀ m' b e, m ≤ m' → 1 ≤ b → ta ^ e ∈ GLa l D m' b →
        ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) →
          P.eval t ≠ 0 → Q.eval t ≠ 0 → COneLPart l (ch m' b (P.eval t / Q.eval t) (ta ^ e)) 1) ∨
    ∃ W, CServes p l D e1 t m ta W) ∧
  (∀ s ta W W', IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → CServes p l D e1 t m ta W' →
    CSameK p D e1 W W') ∧
  (∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
    ∃ ph ∈ (D.Km m).fixingSubgroup, ∃ n, Fr p ph s n ∧ ∀ z ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ph,
      ∃ c : RatFuncZModGaloisGroup p, CKeeps (c * z * c⁻¹) W) ∧
  (∀ s ta W s' ta' W', IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
    IsInertiaSylowGenerator l D m s' ta' → CServes p l D e1 t m ta' W' →
    ∀ m', m ≤ m' → ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
      KummerClassVanishes p l D m' (P.eval t / Q.eval t) →
      ∀ c c', CValAt p D e1 W P Q c → CValAt p D e1 W' P Q c' → COneLPart l c c') ∧
  (∀ m', m ≤ m' → ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
    P.eval t ≠ 0 → Q.eval t ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
    (∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → ∃ c, CValAt p D e1 W P Q c) →
    KummerClassVanishes p l D m' (P.eval t / Q.eval t)) ∧
  (PlacesMeetInOnePlace p l D e1 t m → P0 p l D m t)

end HE
end G
end PadicSections

end
