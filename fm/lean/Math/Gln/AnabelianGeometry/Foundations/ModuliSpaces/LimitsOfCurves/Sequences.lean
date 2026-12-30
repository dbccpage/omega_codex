import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

namespace PadicSections
namespace G
namespace CurveSequenceGaloisGroups
open HE Filter Topology
noncomputable section
variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)
abbrev K1 : Type := Cl (D.Omm 0)
abbrev GLa : Type := GK (D.Omm 0)
abbrev G0 : Subgroup (GK K) := (D.Km 0).fixingSubgroup
def Cyc (j : D.Om →+* K1 D) : Prop :=
  (∀ x, ∃ b, x ∈ LevelCompositumField l D 0 b) ∧ (∀ m, ∃ b, D.Km m ≤ D.Km 0 ⊔ adjRoots (K := K) l b) ∧
    ∀ x : D.Omm 0, j x = algebraMap (D.Omm 0) (K1 D) x
abbrev Pt : Type := ValuationSubring (Cl K) × GK K × ℕ × (K1 D → Cl K)
def IsFrobeniusLimitAlong (j : D.Om →+* K1 D) (g : GK K) (x : GLa D) (F : Filter (Pt D)) : Prop :=
  (∀ᶠ t in F, t.1 ∈ D.PL ∧ Fr p t.2.1 t.1 t.2.2.1 ∧ t.2.2.2 1 = 1) ∧ (∀ v, ∀ᶠ t in F, below t.1 ≠ v) ∧
  Tendsto (fun t : Pt D => t.2.1) F (𝓝 g) ∧
  (∀ a b, ∀ᶠ t in F, t.2.2.2 (a + b) = t.2.2.2 a + t.2.2.2 b ∧ t.2.2.2 (a * b) = t.2.2.2 a * t.2.2.2 b) ∧
  (∀ i, ∀ y ∈ D.R i, ∀ᶠ t in F, t.2.2.2 (j y) = D.ev i t.1 y) ∧
  ∀ a, ∀ᶠ t in F, t.2.2.2 a ∈ kSet (K := K) p ∧ t.2.2.2 (x a) = t.2.2.2 a ^ p ^ t.2.2.1
def IsFrobeniusClusterPoint (j : D.Om →+* K1 D) (g : GK K) (x : GLa D) : Prop := ∃ F : Filter (Pt D), F.NeBot ∧ IsFrobeniusLimitAlong p D j g x F
def HasFrobeniusCompatiblePoint (j : D.Om →+* K1 D) : Prop :=
  ∃ (RR : ValuationSubring D.Om) (pi : RR →+* Cl K), (∀ (g : GK K) x, g • x ∈ RR ↔ x ∈ RR) ∧ IsLocalHom pi ∧
    (∀ (g : GK K) (x : RR) (h : g • (x : D.Om) ∈ RR), pi ⟨_, h⟩ = g (pi x)) ∧ (∃ t, pi t ∉ kSet (K := K) p) ∧
    ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → ∀ U : Subgroup (GK K), IsOpen (U : Set (GK K)) →
      ∃ ph ∈ U, ∃ (n : ℕ) (z : GLa D) (O : ValuationSubring (K1 D)), Fr p ph s n ∧ IsFrobeniusClusterPoint p D j ph z ∧ Fr p z O n ∧
        (∀ y, j y ∈ O ↔ ∃ h : y ∈ RR, pi ⟨y, h⟩ ∈ s) ∧ ∀ a ∈ O, ∃ c ∈ kSet (K := D.Omm 0) p, O.valuation (a - c) < 1
def FiniteKummerCharsDetectProL (j : D.Om →+* K1 D) : Prop :=
  ∃ (m : ℕ) (xs : Finset D.Om), (∀ x ∈ xs, x ∈ D.Omm m ∧ x ≠ 0) ∧ ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
    IsProLElement l g → (∀ x ∈ xs, InKummerKernel p l D m x g) → ∀ z, IsFrobeniusClusterPoint p D j g z → z = 1
def ForAllReconstructionData (P : ∀ (p l : ℕ) (K : Type) [Field K] (D : Datum K), (D.Om →+* K1 D) → Prop) : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : Datum K, DensityEvaluationRootConditions p l D → ∀ j, Cyc l D j → P p l K D j
def NonconstantElementDichotomy : Prop := ForAllReconstructionData fun p l _ _ D j => ∀ io ch, EmbeddingWithCharacters p l D io ch →
  (∀ m, ∀ t ∈ D.Omm m, t ∉ algebraicConstants p D → P0 p l D m t ∨ GOut p l D io ch t) → HasFrobeniusCompatiblePoint p D j ∨ FiniteKummerCharsDetectProL p l D j
def FrobeniusCorrespondenceBasics : Prop := ForAllReconstructionData fun p _ K _ D j => (∀ g ∈ G0 D, ∃ x, IsFrobeniusClusterPoint p D j g x) ∧ IsClosed {q : GK K × GLa D | IsFrobeniusClusterPoint p D j q.1 q.2} ∧
  ∀ g x, IsFrobeniusClusterPoint p D j g x → (∀ n, 1 ≤ n → IsFrobeniusClusterPoint p D j (g ^ n) (x ^ n)) ∧ (∀ y, x (j y) = j (g • y)) ∧
    (∀ (s : GK K) (y : GLa D), (∀ a, y (j a) = j (s • a)) → IsFrobeniusClusterPoint p D j (s * g * s⁻¹) (y * x * y⁻¹)) ∧
    ∀ d m : ℕ, 1 ≤ d → ((∀ c : Cl K, c ^ p ^ d = c → g c = c ^ p ^ m) ↔ ∀ a : K1 D, a ^ p ^ d = a → x a = a ^ p ^ m)
def FrobeniusLimitAlongSequence : Prop := ForAllReconstructionData fun p _ _ _ D j => ∀ g x, IsFrobeniusClusterPoint p D j g x → ∃ t : ℕ → Pt D, IsFrobeniusLimitAlong p D j g x (map t atTop)

end
end CurveSequenceGaloisGroups
end G
end PadicSections
