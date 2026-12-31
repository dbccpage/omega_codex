import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.DecompositionGroup

noncomputable section

namespace PadicSections
namespace K
namespace S3ValI

open ArchimedeanValuationEventually

theorem arch (hT : ValuationSubringsConjugate₂) (K K' : Type) [Field K] [Field K'] [Algebra K K'] (hG : IsGalois K K')
    (W : ValuationSubring K') (a : K') (hA : Arch W.ValueGroup)
    (ha : ∀ σ : K' ≃ₐ[K] K', (∀ x : K', σ x ∈ W ↔ x ∈ W) → σ a = a) :
    ∃ b : K, W.valuation a = W.valuation (algebraMap K K' b) := by
  set L := FiniteGaloisIntermediateField.adjoin K ({a} : Set K')
  have haL : a ∈ (L : IntermediateField K K') :=
    FiniteGaloisIntermediateField.subset_adjoin K ({a} : Set K') (Set.mem_singleton a)
  set aL : L := ⟨a, haL⟩
  set WL : ValuationSubring L := W.comap (algebraMap L K')
  set v : Valuation L W.ValueGroup := W.valuation.comap (algebraMap L K')
  have hv : ∀ x, v x ≤ 1 ↔ x ∈ WL := fun x => W.valuation_le_one_iff _
  have hfix : ∀ τ ∈ FiniteDecompositionField.decomp (K := K) WL, τ aL = aL := by
    intro τ hτ
    set σ : K' ≃ₐ[K] K' := τ.liftNormal K'
    have hστ : ∀ x : L, (algebraMap L K' (τ x)) = σ (algebraMap L K' x) :=
      fun x => (τ.liftNormal_commutes K' x).symm
    have hσL : ∀ c : L, algebraMap L K' c ∈ W ↔ σ (algebraMap L K' c) ∈ W := by
      intro c
      rw [← hστ]
      exact ((FiniteDecompositionField.mem_decomp.1 hτ) c).symm
    obtain ⟨ρ, hρ⟩ := hT L K' inferInstance W (W.comap (σ : K' →+* K'))
      (fun c => by rw [ValuationSubring.mem_comap]; exact hσL c)
    have hκ : ∀ x : K', (σ * ρ.restrictScalars K) x ∈ W ↔ x ∈ W := by
      intro x
      have := hρ x
      rw [ValuationSubring.mem_comap] at this
      exact this
    have h1 := ha _ hκ
    have h2 : ρ a = a := ρ.commutes aL
    rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, h2] at h1
    apply Subtype.ext
    have := hστ aL
    change (τ aL : K') = a
    exact this.trans h1
  obtain ⟨b, hb⟩ := FiniteDecompositionField.finite_main (K := K) (L := L) hT WL v hv hA aL hfix
  refine ⟨b, ?_⟩
  have e : algebraMap K K' b = algebraMap L K' (algebraMap K L b) :=
    IsScalarTower.algebraMap_apply K L K' b
  rw [e]
  exact hb

end S3ValI
end K
end PadicSections

end
