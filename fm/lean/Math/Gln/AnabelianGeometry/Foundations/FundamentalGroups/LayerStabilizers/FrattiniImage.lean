import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugateStabilizers

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem isClosed_frattini_filtration (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, IsClosed (FrattiniFrame.frattiniSeries₂ G l j : Set G)
  | 0 => by rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
  | _ + 1 => by rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem fixingSubgroup_mj_eq_frat (N : ℕ) :
    (FrattiniLayerField K F E l N S).fixingSubgroup = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N := by
  have := tower_isGalois K F E l S
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N, isClosed_frattini_filtration _ l N⟩

theorem imStab_iff (N : ℕ) (W : towerPlace K F E l S) (σ : towerGaloisGroup₂ K F E l S) :
    QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N) σ ∈
        (twStab W).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N)) ↔
      ∀ y : twT K F E l S, y ∈ FrattiniLayerField K F E l N S → (σ y ∈ W.1 ↔ y ∈ W.1) := by
  constructor
  · rintro ⟨ρ, hρ, he⟩ y hy
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at he
    have hφ := (IntermediateField.mem_fixedField_iff _ _).1 hy _ he
    have : σ y = ρ y := by
      have h2 : (ρ * (ρ⁻¹ * σ)) y = ρ ((ρ⁻¹ * σ) y) := rfl
      rw [mul_inv_cancel_left] at h2
      rw [h2]
      exact congrArg ρ hφ
    rw [this]
    exact hρ y
  · intro h
    have hG : IsGalois F (twT K F E l S) := tower_isGalois K F E l S
    have hGM : IsGalois (FrattiniLayerField K F E l N S) (twT K F E l S) :=
      IsGalois.tower_top_of_isGalois F (FrattiniLayerField K F E l N S) (twT K F E l S)
    have hinvM : ∀ y : twT K F E l S, y ∈ FrattiniLayerField K F E l N S → σ.symm y ∈ FrattiniLayerField K F E l N S := by
      intro y hy
      rw [IntermediateField.mem_fixedField_iff] at hy ⊢
      intro φ hφ
      have hc : σ * φ * σ⁻¹ ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N :=
        (FrattiniFrame.frattiniSeries_normal _ l N).conj_mem φ hφ σ
      have h1 := hy _ hc
      have h2 : (σ * φ * σ⁻¹) y = σ (φ (σ.symm y)) := rfl
      rw [h2] at h1
      have h3 := congrArg σ.symm h1
      rw [AlgEquiv.symm_apply_apply] at h3
      exact h3
    obtain ⟨τ, hτ⟩ := PadicSections.K.S3ValT.main (FrattiniLayerField K F E l N S) (twT K F E l S) hGM W.1 (galoisActPlace σ W).1
      (fun a => by
        show (a : twT K F E l S) ∈ W.1 ↔ σ.symm (a : twT K F E l S) ∈ W.1
        have := h (σ.symm (a : twT K F E l S)) (hinvM _ a.2)
        rw [AlgEquiv.apply_symm_apply] at this
        exact this)
    let τ' : towerGaloisGroup₂ K F E l S := τ.restrictScalars F
    have hτ' : τ' ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N := by
      rw [← fixingSubgroup_mj_eq_frat N, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact τ.commutes ⟨x, hx⟩
    have hρ : σ⁻¹ * τ' ∈ twStab W := by
      intro a
      show σ.symm (τ a) ∈ W.1 ↔ a ∈ W.1
      exact hτ a
    have hm : QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N) σ⁻¹ ∈
        (twStab W).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N)) := by
      refine ⟨σ⁻¹ * τ', hρ, ?_⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      have : (σ⁻¹ * τ')⁻¹ * σ⁻¹ = τ'⁻¹ := by group
      rw [this]
      exact inv_mem hτ'
    have := inv_mem hm
    rwa [← map_inv, inv_inv] at this

theorem finite_quot (N : ℕ) (hfd : FiniteDimensional F (FrattiniLayerField K F E l N S)) :
    Finite (towerGaloisGroup₂ K F E l S ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N) := by
  have := tower_isGalois K F E l S
  let H : ClosedSubgroup (towerGaloisGroup₂ K F E l S) := ⟨FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N, isClosed_frattini_filtration _ l N⟩
  have : H.Normal := FrattiniFrame.frattiniSeries_normal _ l N
  exact Finite.of_equiv _ (InfiniteGalois.normalAutEquivQuotient H).symm.toEquiv

end LimitLayerStabilizers
end G
end PadicSections
