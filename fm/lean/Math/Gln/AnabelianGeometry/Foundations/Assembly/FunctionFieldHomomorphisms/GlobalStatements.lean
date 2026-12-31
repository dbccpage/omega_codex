import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps

noncomputable section

namespace PadicSections
namespace G

variable (p l : ℕ) [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)

def IsGeometricOfLevel (m' : ℕ) (g : HE.GK K) : Prop :=
  g ∈ HE.barPart (K := K) p ⊤ ∧ ∃ b, 1 ≤ b ∧ g ∈ HE.GLa l D m' b

def KummerCharacterIdentityAt (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om)
    (y : HE.Cl K) (si si' : HE.Cl K → HE.Cl K) (m' : ℕ) (g : HE.GK K) : Prop :=
  ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ HE.algebraicConstants p D ∧ Q.coeff n ∈ HE.algebraicConstants p D) →
    (∀ n, P.coeff n ∈ D.Omm m' ∧ Q.coeff n ∈ D.Omm m') →
    P ≠ 0 → Q ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
    ∀ b, 1 ≤ b → g ∈ HE.GLa l D m' b →
    ∀ w : HE.Cl K, w ^ (HE.Qb l D b - 1) =
        (HE.mapCoefficients₂ D (si' ∘ io) P).eval y / (HE.mapCoefficients₂ D (si' ∘ io) Q).eval y →
      ch m' b (P.eval t / Q.eval t) g = si (g w / w)

def PointwiseKummerIdentity (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om)
    (y : HE.Cl K) (m0 : ℕ) : Prop :=
  ∀ m', m0 ≤ m' → ∀ g, IsGeometricOfLevel p l D m' g →
    ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ KummerCharacterIdentityAt p l D io ch t y si si' m' g

def KummerIdentityOffClosedSubgroup (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om)
    (y : HE.Cl K) (m0 : ℕ) (si0 : HE.Cl K → HE.Cl K) : Prop :=
  ∀ m', m0 ≤ m' → ∃ Z : Subgroup (HE.GK K), IsClosed (Z : Set (HE.GK K)) ∧
    (¬ ∃ U : Set (HE.GK K), IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
        ∀ g ∈ U, IsGeometricOfLevel p l D m' g → g ∈ Z) ∧
    ∀ g, IsGeometricOfLevel p l D m' g → g ∉ Z →
      ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ (∀ (z : HE.Cl K) (c : ℕ), z ^ (l ^ c) = 1 → si z = si0 z) ∧
        KummerCharacterIdentityAt p l D io ch t y si0 si' m' g

def KummerIdentityNearOne (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om)
    (y : HE.Cl K) (m0 : ℕ) (si0 : HE.Cl K → HE.Cl K) : Prop :=
  ∀ m', m0 ≤ m' → ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ (∀ (z : HE.Cl K) (c : ℕ), z ^ (l ^ c) = 1 → si z = si0 z) ∧
    ∃ U : Set (HE.GK K), IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
      ∀ g ∈ U, IsGeometricOfLevel p l D m' g → KummerCharacterIdentityAt p l D io ch t y si0 si' m' g

def GeometricElementsFix (y : HE.Cl K) (m0 : ℕ) : Prop :=
  ∀ m', m0 ≤ m' → ∀ g, IsGeometricOfLevel p l D m' g → g y = y

def UniformKummerIdentity (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om)
    (y : HE.Cl K) (m0 : ℕ) : Prop :=
  ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ ∀ m', m0 ≤ m' →
    ∃ U : Set (HE.GK K), IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
      ∀ g ∈ U, IsGeometricOfLevel p l D m' g → KummerCharacterIdentityAt p l D io ch t y si si' m' g

end G
end PadicSections

namespace PadicSections
namespace G

def PointwiseAutomorphismExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    ∀ th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p)), Continuous th → GraphDegreeKummerCompatible p D m MD th →
    ∃ y : HE.Cl K, y ∉ HE.kSet (K := K) p ∧ GeometricElementsFix p l D y m ∧ PointwiseKummerIdentity p l D io ch t y m

def OuterAutomorphismOffClosedSubgroup : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ y : HE.Cl K, y ∉ HE.kSet (K := K) p → GeometricElementsFix p l D y m → PointwiseKummerIdentity p l D io ch t y m →
      ∃ si0 si0', HE.IsInverseConstantAutPair (K := K) p si0 si0' ∧ KummerIdentityOffClosedSubgroup p l D io ch t y m si0

def ClosedCoverHasOpenSubgroup : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ (y : HE.Cl K) (si0 si0' : HE.Cl K → HE.Cl K), y ∉ HE.kSet (K := K) p →
      GeometricElementsFix p l D y m → PointwiseKummerIdentity p l D io ch t y m → HE.IsInverseConstantAutPair (K := K) p si0 si0' →
      KummerIdentityOffClosedSubgroup p l D io ch t y m si0 → KummerIdentityNearOne p l D io ch t y m si0

def UniformAutomorphismByCompactness : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ (y : HE.Cl K) (si0 si0' : HE.Cl K → HE.Cl K), y ∉ HE.kSet (K := K) p →
      GeometricElementsFix p l D y m → PointwiseKummerIdentity p l D io ch t y m → HE.IsInverseConstantAutPair (K := K) p si0 si0' →
      KummerIdentityOffClosedSubgroup p l D io ch t y m si0 → KummerIdentityNearOne p l D io ch t y m si0 → UniformKummerIdentity p l D io ch t y m

theorem exists_forall_coeff_mem_omm {K : Type} [Field K] (D : HE.Datum K) (hmono : Monotone D.Omm)
    (hex : ∀ x : D.Om, ∃ m, x ∈ D.Omm m) (P : Polynomial D.Om) :
    ∃ M, ∀ n, P.coeff n ∈ D.Omm M := by
  choose f hf using hex
  refine ⟨P.support.sup (fun n => f (P.coeff n)), fun n => ?_⟩
  by_cases hn : n ∈ P.support
  · exact hmono (Finset.le_sup (f := fun n => f (P.coeff n)) hn) (hf _)
  · rw [Polynomial.notMem_support_iff.mp hn]
    exact zero_mem _

theorem uniform_automorphism_of_steps (h1 : PointwiseAutomorphismExists) (h2 : OuterAutomorphismOffClosedSubgroup) (h3 : ClosedCoverHasOpenSubgroup) (h4 : UniformAutomorphismByCompactness) : BlockG := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo th hc hL
  obtain ⟨y, hy, hF, hP⟩ := h1 p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo th hc hL
  obtain ⟨si0, si0', hA0, hO⟩ := h2 p l hl hpl ka K hK D hR io ch hKo m t htm htk y hy hF hP
  have hN := h3 p l hl hpl ka K hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 hO
  obtain ⟨si, si', hA, hU⟩ := h4 p l hl hpl ka K hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP
    hA0 hO hN
  refine ⟨y, si, si', hy, hA, ?_⟩
  intro P Q hcf hP0 hQ0
  have hmono : Monotone D.Omm := hR.2.1.2.1
  obtain ⟨m1, hm1⟩ := hR.2.1.2.2.1 (P.eval t / Q.eval t)
  obtain ⟨mP, hmP⟩ := exists_forall_coeff_mem_omm D hmono hR.2.1.2.2.1 P
  obtain ⟨mQ, hmQ⟩ := exists_forall_coeff_mem_omm D hmono hR.2.1.2.2.1 Q
  set M := max m (max m1 (max mP mQ)) with hM
  have hm' : P.eval t / Q.eval t ∈ D.Omm M := hmono (by omega) hm1
  have hco : ∀ n, P.coeff n ∈ D.Omm M ∧ Q.coeff n ∈ D.Omm M :=
    fun n => ⟨hmono (by omega) (hmP n), hmono (by omega) (hmQ n)⟩
  obtain ⟨U, hUo, h1U, hE⟩ := hU M (le_max_left _ _)
  refine ⟨M, 1, U, hm', le_rfl, Nat.coprime_one_left _, hUo, h1U, ?_⟩
  intro b hb g hgU hgb hgL w hw
  rw [pow_one, pow_one]
  exact hE g hgU ⟨hgb, b, hb, hgL⟩ P Q hcf hco hP0 hQ0 hm' b hb hgL w hw

end G
end PadicSections
