import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def BoA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    ∀ (σ : Ω ≃ₐ[K] Ω) (X : T.M), act T σ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (σ • X)

def BoB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    ∀ x : T.M, ZarhinThetaJacobians.cl T x ∈ Lc k T x

def BoC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    ∀ m : ℕ, ¬ p ∣ m → ∀ X : T.M, m • X ∈ T.Λ → T.fl X ≤ k0 K k Ω

def BoD : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [AddCommGroup G] (n : Type) [Fintype n]
    (ι₀ : (n → ℚ_[l]) →+ G), (∀ x, ι₀ x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) →
    ∀ (S : AddSubgroup G) (j : ℕ), ∃ F : Finset G, ∀ t ∈ ι₀.range, l ^ j • t ∈ S → ∃ q ∈ F, t - q ∈ S

def BoE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ F : Finset (ZarhinThetaJacobians.ThetaQuotientGroup T),
    ∃ F₂ : IntermediateField K Ω, F₂.FG ∧ ∀ σ : Ω ≃ₐ[K] Ω, Fix F₂ σ → ∀ q ∈ F, act T σ q = q

def BoF : Prop :=
  ∀ (G : Type) [AddCommGroup G] (l : ℕ), l.Prime → ∀ (R S : AddSubgroup G), S ≤ R →
    (∀ y ∈ R, ∃ j : ℕ, l ^ j • y = 0) → ∀ f : G →+ G, (∀ y ∈ R, f y ∈ R) → (∀ y ∈ S, f y ∈ S) →
    (∀ y ∈ R, l ^ 2 • y ∈ S → f y - y ∈ S) → ∀ y ∈ R, f y - y ∉ S →
    ∃ m : ℕ, l • ((f^[m]) y - y) ∈ S ∧ (f^[m]) y - y ∉ S

def BoG : Prop :=
  ∀ (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (A B : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)), IsZeroSetOfSections k T A → IsZeroSetOfSections k T B → IsZeroSetOfSections k T (A ∩ B)

section Cov

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def IsCoveredByStabiliserCosets (T : ThetaVarietyData K Ω) (R V : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) : Prop :=
  ∃ P : Finset (ZarhinThetaJacobians.ThetaQuotientGroup T × T.M), (∀ a ∈ P, Lc k T a.2 ≠ Set.univ) ∧
    ∀ y ∈ V, y ∈ R → ∃ a ∈ P, y - a.1 ∈ Sbw (Lc k T a.2)

theorem isCoveredByStabiliserCosets_mono {T : ThetaVarietyData K Ω} {R V V' : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)} (hV : ∀ y ∈ V, y ∈ R → y ∈ V')
    (h : IsCoveredByStabiliserCosets k T R V') : IsCoveredByStabiliserCosets k T R V := by
  obtain ⟨P, hP, hc⟩ := h
  exact ⟨P, hP, fun y hy hyR => hc y (hV y hy hyR) hyR⟩

theorem isCoveredByStabiliserCosets_union {T : ThetaVarietyData K Ω} {R A B : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)} (hA : IsCoveredByStabiliserCosets k T R A) (hB : IsCoveredByStabiliserCosets k T R B) :
    IsCoveredByStabiliserCosets k T R (A ∪ B) := by
  obtain ⟨P, hP, hc⟩ := hA
  obtain ⟨P', hP', hc'⟩ := hB
  refine ⟨P ∪ P', fun a ha => ?_, fun y hy hyR => ?_⟩
  · rcases Finset.mem_union.1 ha with h | h
    · exact hP a h
    · exact hP' a h
  · rcases hy with hy | hy
    · obtain ⟨a, ha, h⟩ := hc y hy hyR
      exact ⟨a, Finset.mem_union_left _ ha, h⟩
    · obtain ⟨a, ha, h⟩ := hc' y hy hyR
      exact ⟨a, Finset.mem_union_right _ ha, h⟩

theorem isCoveredByStabiliserCosets_empty {T : ThetaVarietyData K Ω} {R : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)} : IsCoveredByStabiliserCosets k T R ∅ :=
  ⟨∅, fun a ha => absurd ha (Finset.notMem_empty a), fun y hy => absurd hy (Set.notMem_empty y)⟩

theorem isCoveredByStabiliserCosets_biUnion {T : ThetaVarietyData K Ω} {R : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)} {ι : Type} (s : Finset ι) (f : ι → Set (ZarhinThetaJacobians.ThetaQuotientGroup T))
    (h : ∀ i ∈ s, IsCoveredByStabiliserCosets k T R (f i)) : IsCoveredByStabiliserCosets k T R (⋃ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isCoveredByStabiliserCosets_empty (k := k) (T := T) (R := R))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isCoveredByStabiliserCosets_union (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isCoveredByStabiliserCosets_fin {T : ThetaVarietyData K Ω} {R V : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)} (h : IsCoveredByStabiliserCosets k T R V) :
    ∃ (m : ℕ) (t : Fin m → ZarhinThetaJacobians.ThetaQuotientGroup T) (x : Fin m → T.M), (∀ i, Lc k T (x i) ≠ Set.univ) ∧
      ∀ y ∈ V, y ∈ R → ∃ i, y - t i ∈ Sbw (Lc k T (x i)) := by
  obtain ⟨P, hP, hc⟩ := h
  let e := P.equivFin
  refine ⟨P.card, fun i => (e.symm i).1.1, fun i => (e.symm i).1.2, fun i => hP _ (e.symm i).2,
    fun y hy hyR => ?_⟩
  obtain ⟨a, ha, h⟩ := hc y hy hyR
  refine ⟨e ⟨a, ha⟩, ?_⟩
  simpa using h

end Cov

end PadicSections.G.Mv
