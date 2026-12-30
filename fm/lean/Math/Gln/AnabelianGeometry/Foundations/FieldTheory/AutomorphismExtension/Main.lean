import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.TowerPreserved

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem twisted_aut_of_restriction (hPt : TowerPlacesOverPoints) (k L A F AA : Type) [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F]
    [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (halg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (si : A ≃+* A) (h : twT k L A l S ≃+* twT k L A l S)
    (τ₀ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (h1 : ∀ y, τ₀ (io y) = io (h y))
    (h2 : ∀ b : A, τ₀ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b)))
    (hhsi : ∀ y : twT k L A l S, ((h y : twT k L A l S) : A) = si (y : A))
    (Wη : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S))
    (hη : ∀ y : twT k L A l S,
      Wη.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1) :
    ∃ τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ y, τ (io y) = io (h y)) ∧ (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) =
        algebraMap F _ (algebraMap A F (si b))) ∧ ∀ m, τ m ∈ Wη.1 ↔ m ∈ Wη.1 := by
  have h1s : ∀ y, τ₀.symm (io y) = io (h.symm y) := by
    intro y; apply τ₀.injective; rw [h1]; simp
  have h2s : ∀ b : A, τ₀.symm (algebraMap F _ (algebraMap A F b)) =
      algebraMap F _ (algebraMap A F (si.symm b)) := by
    intro b; apply τ₀.injective; rw [h2]; simp
  have hhs : ∀ y : twT k L A l S, si.symm (y : A) = ((h.symm y : twT k L A l S) : A) := by
    intro y
    apply si.injective
    rw [RingEquiv.apply_symm_apply, ← hhsi, RingEquiv.apply_symm_apply]
  let W₁ : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S) :=
    ⟨Wη.1.comap τ₀.symm.toRingHom, fun htop => Wη.2.1 (by
        ext x
        refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
        have : τ₀ x ∈ Wη.1.comap τ₀.symm.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
        rw [ValuationSubring.mem_comap] at this
        simpa using this),
      fun c => by
        rw [ValuationSubring.mem_comap]
        change τ₀.symm _ ∈ Wη.1
        rw [h2s]; exact Wη.2.2 _⟩
  have hW₁ : ∀ y : twT k L A l S,
      W₁.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1 := by
    intro y
    show (Wη.1.comap τ₀.symm.toRingHom).valuation _ < 1
    rw [placeComapAut_comap_lt, map_sub, h1s, h2s, hhs]
    exact hη _
  let xi : twT k L A l S →+* A := (twT k L A l S).val.toRingHom
  have hxi : ∀ c : k, xi (algebraMap L _ (algebraMap k L c)) = algebraMap k A c := by
    intro c
    exact (IsScalarTower.algebraMap_apply k L A c).symm
  obtain ⟨j, hj1, hj2⟩ := ((hPt k L A F AA l hB hAA halg hl hlk S hS io hio).1 xi hxi).2 W₁ Wη
    hW₁ hη
  refine ⟨τ₀.trans j.toRingEquiv, fun y => ?_, fun b => ?_, fun m => ?_⟩
  · show j (τ₀ (io y)) = io (h y)
    rw [h1, hj1]
  · show j (τ₀ _) = _
    rw [h2, AlgEquiv.commutes]
  · show j (τ₀ m) ∈ Wη.1 ↔ m ∈ Wη.1
    rw [hj2]
    show τ₀.symm (τ₀ m) ∈ Wη.1 ↔ m ∈ Wη.1
    rw [RingEquiv.symm_apply_apply]

theorem automorphismExtension_of_embedding_of_points (hIo : TowerEmbeddingExists) (hPt : TowerPlacesOverPoints) : TowerAutomorphismExtension := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA halg hl hlk S hS io hio si h hLh hLhs hk hks
    hSS
  obtain ⟨τ₀, h1, h2⟩ := twisted_aut_preserves_tower hIo k L A F AA l hB hAA halg hl hlk S hS io hio si h hLh hLhs
    hk hks hSS
  exact ⟨⟨τ₀, h1, h2⟩, fun hhsi Wη hη =>
    twisted_aut_of_restriction hPt k L A F AA l hB hAA halg hl hlk S hS io hio si h τ₀ h1 h2 hhsi Wη hη⟩

end G
end PadicSections
