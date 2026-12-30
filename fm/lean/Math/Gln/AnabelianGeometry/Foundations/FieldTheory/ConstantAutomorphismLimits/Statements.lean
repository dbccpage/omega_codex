import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.GlobalStatements

noncomputable section

namespace PadicSections
namespace G

def AgreeOnPrimePowerRootsOfUnity (l : ℕ) {K : Type} [Field K] (s t : HE.Cl K → HE.Cl K) : Prop :=
  ∀ (z : HE.Cl K) (c : ℕ), z ^ (l ^ c) = 1 → s z = t z

def OuterMapDependsOnRootsOfUnity : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m (y : HE.Cl K), GeometricElementsFix p l D y m → (∀ b, 1 ≤ b → 2 ≤ HE.Qb l D b) →
    ∀ si si' ta ta' ro ro' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p si si' →
      HE.IsInverseConstantAutPair (K := K) p ta ta' → HE.IsInverseConstantAutPair (K := K) p ro ro' → AgreeOnPrimePowerRootsOfUnity l si ta →
    ∀ m', m ≤ m' → ∀ (t : D.Om) g, IsGeometricOfLevel p l D m' g →
      KummerCharacterIdentityAt p l D io ch t y si ro' m' g → KummerCharacterIdentityAt p l D io ch t y ta ro' m' g

def FinitelyManyConstantsAtLevel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m', {x : D.Om | x ∈ HE.algebraicConstants p D ∧ x ∈ D.Omm m'}.Finite

def NearOneEqualityDescends : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ (y : HE.Cl K), GeometricElementsFix p l D y m → (∀ b, 1 ≤ b → 2 ≤ HE.Qb l D b) →
    ∀ si si' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p si si' →
    ∀ m' m'', m ≤ m' → m' ≤ m'' → ∀ U : Set (HE.GK K), IsOpen U → (1 : HE.GK K) ∈ U →
      (∀ g ∈ U, IsGeometricOfLevel p l D m'' g → KummerCharacterIdentityAt p l D io ch t y si si' m'' g) →
      ∃ U' : Set (HE.GK K), IsOpen U' ∧ (1 : HE.GK K) ∈ U' ∧
        ∀ g ∈ U', IsGeometricOfLevel p l D m' g → KummerCharacterIdentityAt p l D io ch t y si si' m' g

def ConstantAutomorphismCompactness : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (K : Type) [Field K] [CharP K p] (si0 : HE.Cl K → HE.Cl K) (S : ℕ → Set (HE.Cl K)),
    (∀ n, (S n).Finite ∧ S n ⊆ HE.kSet (K := K) p) →
    ∀ C : ℕ → (HE.Cl K → HE.Cl K) → (HE.Cl K → HE.Cl K) → Prop,
    (∀ n si si' ta ta', HE.IsInverseConstantAutPair (K := K) p si si' → HE.IsInverseConstantAutPair (K := K) p ta ta' →
      AgreeOnPrimePowerRootsOfUnity l si si0 → AgreeOnPrimePowerRootsOfUnity l ta si0 → (∀ x ∈ S n, si x = ta x ∧ si' x = ta' x) →
      C n si si' → C n ta ta') →
    (∀ n si si', HE.IsInverseConstantAutPair (K := K) p si si' → AgreeOnPrimePowerRootsOfUnity l si si0 → C (n + 1) si si' → C n si si') →
    (∀ n, ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ AgreeOnPrimePowerRootsOfUnity l si si0 ∧ C n si si') →
    ∃ si si', HE.IsInverseConstantAutPair (K := K) p si si' ∧ AgreeOnPrimePowerRootsOfUnity l si si0 ∧ ∀ n, C n si si'

def FieldSizeGeTwo : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ (y : HE.Cl K) (si0 si0' : HE.Cl K → HE.Cl K), y ∉ HE.kSet (K := K) p →
      GeometricElementsFix p l D y m → PointwiseKummerIdentity p l D io ch t y m → HE.IsInverseConstantAutPair (K := K) p si0 si0' →
      KummerIdentityOffClosedSubgroup p l D io ch t y m si0 → KummerIdentityNearOne p l D io ch t y m si0 →
      ∀ b, 1 ≤ b → 2 ≤ HE.Qb l D b

theorem kummerCharacterIdentity_congr_on_constants {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (t : D.Om) (y : HE.Cl K)
    (o s' u' : HE.Cl K → HE.Cl K) (m' : ℕ) (g : HE.GK K)
    (hag : ∀ x ∈ io '' {x : D.Om | x ∈ HE.algebraicConstants p D ∧ x ∈ D.Omm m'}, s' x = u' x)
    (hE : KummerCharacterIdentityAt p l D io ch t y o s' m' g) : KummerCharacterIdentityAt p l D io ch t y o u' m' g := by
  intro P Q hk hm hP hQ hh b hb hg w hw
  have key : ∀ R : Polynomial D.Om, (∀ n, R.coeff n ∈ HE.algebraicConstants p D ∧ R.coeff n ∈ D.Omm m') →
      HE.mapCoefficients₂ D (s' ∘ io) R = HE.mapCoefficients₂ D (u' ∘ io) R := by
    intro R hR
    unfold HE.mapCoefficients₂
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [Function.comp]
    rw [hag _ ⟨_, hR n, rfl⟩]
  refine hE P Q hk hm hP hQ hh b hb hg w ?_
  rw [key P (fun n => ⟨(hk n).1, (hm n).1⟩), key Q (fun n => ⟨(hk n).2, (hm n).2⟩)]
  exact hw

theorem uniformAutomorphismByCompactness_of (ha : OuterMapDependsOnRootsOfUnity) (hb : FinitelyManyConstantsAtLevel) (hc : NearOneEqualityDescends) (hk : ConstantAutomorphismCompactness) (hq : FieldSizeGeTwo) :
    UniformAutomorphismByCompactness := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 hO hN
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hQ := hq p l hl hpl ka K hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 hO hN
  have hA := ha p l hl hpl ka K hK D hR io ch hKo m y hF hQ
  have hL := hc p l hl hpl ka K hK D hR io ch hKo m t htm htk y hF hQ
  obtain ⟨si, si', hAs, -, hall⟩ := hk p l hl hpl K si0
    (fun n => io '' {x : D.Om | x ∈ HE.algebraicConstants p D ∧ x ∈ D.Omm (m + n)})
    (fun n => ⟨(hb p l hl hpl ka K hK D hR io ch hKo (m + n)).image io, by
      rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hKo.1.2.1 hx⟩)
    (fun n s s' => ∃ U : Set (HE.GK K), IsOpen U ∧ (1 : HE.GK K) ∈ U ∧
      ∀ g ∈ U, IsGeometricOfLevel p l D (m + n) g → KummerCharacterIdentityAt p l D io ch t y s s' (m + n) g)
    (by
      rintro n s s' u u' hs hu hts htu hag ⟨U, hU, h1, hE⟩
      refine ⟨U, hU, h1, fun g hg hd => ?_⟩
      have e2 := hA s s' si0 si0' s s' hs hA0 hs hts (m + n) (by omega) t g hd (hE g hg hd)
      have e3 := kummerCharacterIdentity_congr_on_constants D io ch t y si0 s' u' (m + n) g (fun x hx => (hag x hx).2) e2
      exact hA si0 si0' u u' u u' hA0 hu hu (fun z c h => (htu z c h).symm) (m + n) (by omega)
        t g hd e3)
    (by
      rintro n s s' hs - ⟨U, hU, h1, hE⟩
      exact hL s s' hs (m + n) (m + (n + 1)) (by omega) (by omega) U hU h1 hE)
    (by
      intro n
      obtain ⟨s, s', hs, ht, U, hU, h1, hE⟩ := hN (m + n) (by omega)
      exact ⟨s, s', hs, ht, U, hU, h1, fun g hg hd =>
        hA si0 si0' s s' s s' hA0 hs hs (fun z c h => (ht z c h).symm) (m + n) (by omega) t g hd
          (hE g hg hd)⟩)
  refine ⟨si, si', hAs, fun m' hm' => ?_⟩
  obtain ⟨U, hU, h1, hE⟩ := hall (m' - m)
  have e : m + (m' - m) = m' := by omega
  rw [e] at hE
  exact ⟨U, hU, h1, hE⟩

end G
end PadicSections
