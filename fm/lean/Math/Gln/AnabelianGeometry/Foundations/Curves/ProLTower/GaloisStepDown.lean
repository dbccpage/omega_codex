import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace TowerStepDown

variable {F T : Type} [Field F] [Field T] [Algebra F T]

theorem step_down [IsGalois F T] (l : ℕ) [Fact l.Prime]
    (hl : ∀ N : Subgroup (T ≃ₐ[F] T), N.Normal → IsOpen (N : Set (T ≃ₐ[F] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    (E : IntermediateField F T) [FiniteDimensional F E] (hE : E ≠ ⊥) :
    ∃ E₁ : IntermediateField F T, ∃ h : E₁ ≤ E, E₁ ≠ E ∧
      IsGalois E₁ (IntermediateField.extendScalars h) := by
  let U := E.fixingSubgroup
  let M := IntermediateField.normalClosure F E T
  let N := M.fixingSubgroup
  have hNn : N.Normal := IsGalois.fixingSubgroup_normal_of_isGalois M
  have hNo : IsOpen (N : Set (T ≃ₐ[F] T)) := IntermediateField.fixingSubgroup_isOpen M
  obtain ⟨a, ha⟩ := hl N hNn hNo
  have hNU : N ≤ U :=
    IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure E)
  let π := QuotientGroup.mk' N
  have hcard : Nat.card ((T ≃ₐ[F] T) ⧸ N) = l ^ a := by rw [← Subgroup.index_eq_card, ha]
  have hQ : IsPGroup l ((T ≃ₐ[F] T) ⧸ N) := IsPGroup.of_card hcard
  have : Finite ((T ≃ₐ[F] T) ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  have : Group.IsNilpotent ((T ≃ₐ[F] T) ⧸ N) := hQ.isNilpotent
  have hUtop : U ≠ ⊤ := by
    intro hU
    apply hE
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    change IntermediateField.fixedField U = ⊥
    rw [hU, ← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
  have hker : π.ker ≤ U := by rw [QuotientGroup.ker_mk']; exact hNU
  have hmem : ∀ g, g ∈ U ↔ π g ∈ U.map π := fun g => by
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hker]
  have hmap : U.map π ≠ ⊤ := by
    intro h
    apply hUtop
    rw [← Subgroup.comap_map_eq_self hker, h, Subgroup.comap_top]
  have hlt := Group.normalizerCondition_of_isNilpotent (U.map π) (lt_top_iff_ne_top.2 hmap)
  obtain ⟨q, hq1, hq2⟩ := SetLike.exists_of_lt hlt
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective N q
  have hτU : τ ∉ U := fun h => hq2 ((hmem τ).1 h)
  let U' := Subgroup.normalizer (U : Set (T ≃ₐ[F] T))
  have hτn : τ ∈ U' := by
    refine Subgroup.mem_normalizer_iff.2 fun u => ?_
    rw [hmem u, hmem (τ * u * τ⁻¹), map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.1 hq1 (π u)
  have hUU' : U ≤ U' := Subgroup.le_normalizer
  have hU'o : IsOpen (U' : Set (T ≃ₐ[F] T)) := Subgroup.isOpen_mono (hNU.trans hUU') hNo
  have hU'c : IsClosed (U' : Set (T ≃ₐ[F] T)) := Subgroup.isClosed_of_isOpen U' hU'o
  let E₁ := IntermediateField.fixedField U'
  have hfix : E₁.fixingSubgroup = U' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U', hU'c⟩
  have hEU : IntermediateField.fixedField U = E := InfiniteGalois.fixedField_fixingSubgroup E
  have hE₁E : E₁ ≤ E := by
    rw [← hEU]
    exact IntermediateField.fixedField_antitone hUU'
  refine ⟨E₁, hE₁E, ?_, ?_⟩
  · intro heq
    apply hτU
    have h1 : τ ∈ E₁.fixingSubgroup := by rw [hfix]; exact hτn
    rw [heq] at h1
    exact h1
  · have hsep : Algebra.IsSeparable E₁ (IntermediateField.extendScalars hE₁E) :=
      Algebra.isSeparable_tower_bot_of_isSeparable E₁ _ T
    have hnorm : Normal E₁ (IntermediateField.extendScalars hE₁E) := by
      rw [IntermediateField.normal_iff_forall_map_le']
      rintro σ y ⟨x, hx, rfl⟩
      have hx0 : x ∈ E := (IntermediateField.mem_extendScalars hE₁E).1 hx
      apply (IntermediateField.mem_extendScalars hE₁E).2
      let σ' : T ≃ₐ[F] T := σ.restrictScalars F
      have hσ' : σ' ∈ U' := by
        rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
        intro z hz
        exact σ.commutes ⟨z, hz⟩
      show σ' x ∈ E
      rw [← hEU] at hx0 ⊢
      rw [IntermediateField.mem_fixedField_iff] at hx0 ⊢
      intro ρ hρ
      have h2 : σ'⁻¹ * ρ * σ' ∈ U := (Subgroup.mem_normalizer_iff''.1 hσ' ρ).1 hρ
      have h3 := hx0 _ h2
      have h4 : ρ (σ' x) = σ' ((σ'⁻¹ * ρ * σ') x) := by
        simp [AlgEquiv.mul_apply]
      show ρ (σ' x) = σ' x
      rw [h4, h3]
    exact ⟨⟩

end TowerStepDown

end PadicSections.G.Mv
