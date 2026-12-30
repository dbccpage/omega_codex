import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.ResiduePowerMap
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace ClosureIsoValuationTransport

open ResiduePowerAction

theorem acts_tr {A B : Type} [Field A] [Field B] (φ : A ≃+* B) (σ : A → A) (τ : B → B)
    (h : ∀ x, φ (σ x) = τ (φ x)) (s : ValuationSubring B) (e : ℕ) :
    Acts σ (s.comap φ.toRingHom) e ↔ Acts τ s e := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · obtain ⟨a, rfl⟩ := φ.surjective b
      have := h1 a
      rw [← h]; exact this
    · obtain ⟨a, rfl⟩ := φ.surjective b
      have := h2 a hb
      rw [comap_valuation_lt_one_iff_map] at this
      rw [← h]; simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show φ (σ a) ∈ s ↔ φ a ∈ s
      rw [h]; exact h1 _
    · rw [comap_valuation_lt_one_iff_map]
      have := h2 (φ a) ha
      simpa [h] using this

theorem ne_top_tr {A B : Type} [Field A] [Field B] (φ : A ≃+* B) (s : ValuationSubring B)
    (hs : s ≠ ⊤) : s.comap φ.toRingHom ≠ ⊤ := by
  intro h
  apply hs
  ext b
  refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
  obtain ⟨a, rfl⟩ := φ.surjective b
  have : a ∈ s.comap φ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
  exact this

theorem comap_symm {A B : Type} [Field A] [Field B] (φ : A ≃+* B) (s : ValuationSubring A) :
    (s.comap φ.symm.toRingHom).comap φ.toRingHom = s := by
  ext a
  show φ.symm (φ a) ∈ s ↔ a ∈ s
  rw [RingEquiv.symm_apply_apply]

theorem below_tr {K : Type} [Field K] (M : IntermediateField K (HE.Cl K))
    (φ : HE.Cl M ≃+* HE.Cl K) (hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = x)
    (s : ValuationSubring (HE.Cl K)) :
    (HE.below (s.comap φ.toRingHom)).comap (algebraMap K M) = HE.below s := by
  ext x
  show φ (algebraMap M (HE.Cl M) (algebraMap K M x)) ∈ s ↔ algebraMap K (HE.Cl K) x ∈ s
  rw [hφ]
  rfl

end ClosureIsoValuationTransport
end G
end PadicSections
