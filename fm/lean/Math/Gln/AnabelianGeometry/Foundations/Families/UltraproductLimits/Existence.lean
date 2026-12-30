import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LimitDataExistence₂

open B FrattiniFrame FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

def UltralimitFirstPropertyForAll : Prop :=
  ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (k L : ℕ → Type)
    [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] (g : ℤ),
    Std (k := k) (L := L) g → A1 (k := k) (L := L) U

def UltralimitThirdPropertyForAll : Prop :=
  ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (k L : ℕ → Type)
    [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] (g : ℤ),
    Std (k := k) (L := L) g → ∀ S : IntermediateField (UP U k) (UP U L),
      (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → ∃ pl, A3 S pl

def UltraproductEmbeddingProperty : Prop :=
  ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (k L A : ℕ → Type)
    [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)]
    [∀ i, Algebra (L i) (A i)] (Q : Type) [Group Q] (g : ℤ) (p l m b n : ℕ)
    (S : Fin n → ∀ i, HPlace (k i) (L i))
    (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
    (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
    (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf) (As : Type) [Field As] [Algebra Sf As],
    LimitEmbeddingExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As

def UltralimitExistenceForAll : Prop :=
  ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (k L A : ℕ → Type)
    [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)]
    [∀ i, Algebra (L i) (A i)] (Q : Type) [Group Q] (g : ℤ) (p l m b n : ℕ)
    (S : Fin n → ∀ i, HPlace (k i) (L i))
    (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
    (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
    (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf) (As : Type) [Field As] [Algebra Sf As],
    LimitQuotientMapExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As

set_option synthInstance.maxHeartbeats 400000 in
theorem limEx_of (h1 : UltralimitFirstPropertyForAll) (h3 : UltralimitThirdPropertyForAll) (hE : UltraproductEmbeddingProperty) (hX : UltralimitExistenceForAll) : LimitIsomorphismProperties.LimitDataExist := by
  intro F hF U hU ix
  obtain ⟨⟨hk, hch, hfb, hl, hl0, hi⟩, hp⟩ := hF
  have hstd : Std (k := kS F) (L := GeneralFunctionFieldSequence F ix) (F.g : ℤ) := fun i =>
    ⟨hk, (hi (ix i)).1, (hi (ix i)).2.1⟩
  obtain ⟨S, hS⟩ := h1 U hU (kS F) (GeneralFunctionFieldSequence F ix) (F.g : ℤ) hstd
  obtain ⟨pl, hpl1, hpl2, hpl3⟩ := h3 U hU (kS F) (GeneralFunctionFieldSequence F ix) (F.g : ℤ) hstd S hS
  have hr : Set.range (S.val) = BoundedDegreeClasses (k := kS F) U := by
    rw [← hS]; ext x; simp
  have lay : FramedCurveLimitHypothesesGeneral (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b) (GeneralLabelSequence F ix)
      (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) S S.val pl (AlgebraicClosure S) := by
    refine ⟨hstd, hp, fun _ => hch, fun _ => hfb, hl, fun _ => hl0,
      fun i => ⟨(hi (ix i)).2.2.2.2.1, (hi (ix i)).2.2.2.2.2.1⟩,
      fun i => ⟨(hi (ix i)).2.2.1, (hi (ix i)).2.2.2.1, (hi (ix i)).2.2.2.2.2.2.1,
        (hi (ix i)).2.2.2.2.2.2.2.1, (hi (ix i)).2.2.2.2.2.2.2.2⟩,
      hr, fun P x => hpl1 P x, hpl2, hpl3, inferInstance, inferInstance⟩
  obtain ⟨J, hJ⟩ := hE U hU (kS F) (GeneralFunctionFieldSequence F ix) (GeneralClosureSequence F ix) F.Q (F.g : ℤ) F.p F.l F.m F.b F.n
    (GeneralLabelSequence F ix) (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) S S.val pl (AlgebraicClosure S) lay
  obtain ⟨nuL, hnu⟩ := hX U hU (kS F) (GeneralFunctionFieldSequence F ix) (GeneralClosureSequence F ix) F.Q (F.g : ℤ) F.p F.l F.m F.b F.n
    (GeneralLabelSequence F ix) (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) S S.val pl (AlgebraicClosure S) lay J hJ
  exact ⟨⟨S, S.val, pl, AlgebraicClosure S, J, nuL, lay, hnu⟩⟩

end LimitDataExistence₂
end G
end PadicSections
