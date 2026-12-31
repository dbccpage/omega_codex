import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ApproximationStatement

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem exists_finite_fixedField_of_isOpen {K : Type} [Field K] (N₁ : Subgroup (HE.GK K))
    (hN : IsOpen (N₁ : Set (HE.GK K))) (ζ : HE.Cl K) (hζ : ∀ σ ∈ N₁, σ ζ = ζ) :
    ∃ L : IntermediateField K (HE.Cl K), FiniteDimensional K L ∧ ζ ∈ L ∧
      (∀ σ ∈ N₁, ∀ x ∈ L, σ x = x) ∧ (∀ g : HE.GK K, (∀ x ∈ L, g x = x) → g ∈ N₁) := by
  classical
  obtain ⟨E₀, hE₀f, hE₀⟩ :=
    (krullTopology_mem_nhds_one_iff K (HE.Cl K) (N₁ : Set (HE.GK K))).mp (hN.mem_nhds N₁.one_mem)
  have hζi : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
  have : FiniteDimensional K K⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζi
  let E₁ : IntermediateField K (HE.Cl K) := E₀ ⊔ K⟮ζ⟯
  have : FiniteDimensional K E₁ := IntermediateField.finiteDimensional_sup _ _
  let E : IntermediateField K (HE.Cl K) := normalClosure K E₁ (HE.Cl K)
  have : FiniteDimensional K E := normalClosure.is_finiteDimensional K E₁ (HE.Cl K)
  have : Normal K E := normalClosure.normal K E₁ (HE.Cl K)
  have hE₁E : E₁ ≤ E := IntermediateField.le_normalClosure E₁
  have hζE : ζ ∈ E := hE₁E (le_sup_right (a := E₀) (IntermediateField.mem_adjoin_simple_self K ζ))
  have hE₀E : E₀ ≤ E := le_trans le_sup_left hE₁E
  let H : Subgroup (E ≃ₐ[K] E) := N₁.map (AlgEquiv.restrictNormalHom E)
  let L : IntermediateField K (HE.Cl K) := (IntermediateField.fixedField H).map E.val
  have hmemL : ∀ x, x ∈ L ↔ ∃ y ∈ IntermediateField.fixedField H, (y : HE.Cl K) = x := by
    intro x
    exact IntermediateField.mem_map (S := IntermediateField.fixedField H) (f := E.val)
  have hres : ∀ (σ : HE.GK K) (y : E), ((AlgEquiv.restrictNormalHom E σ y : E) : HE.Cl K) = σ y :=
    fun σ y => AlgEquiv.restrictNormalHom_apply E σ y
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · haveI : FiniteDimensional K (IntermediateField.fixedField H) := inferInstance
    exact (IntermediateField.equivMap (IntermediateField.fixedField H) E.val).toLinearEquiv.finiteDimensional
  · refine (hmemL ζ).2 ⟨⟨ζ, hζE⟩, ?_, rfl⟩
    rintro ⟨τ, hτ⟩
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hτ
    apply Subtype.ext
    show ((AlgEquiv.restrictNormalHom E σ ⟨ζ, hζE⟩ : E) : HE.Cl K) = ζ
    rw [hres]
    exact hζ σ hσ
  · intro σ hσ x hx
    obtain ⟨y, hy, rfl⟩ := (hmemL x).1 hx
    have h1 := (IntermediateField.mem_fixedField_iff H y).1 hy (AlgEquiv.restrictNormalHom E σ)
      (Subgroup.mem_map_of_mem _ hσ)
    rw [← hres, h1]
  · intro g hg
    have hgH : AlgEquiv.restrictNormalHom E g ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H]
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      apply Subtype.ext
      rw [hres]
      exact hg _ ((hmemL _).2 ⟨y, hy, rfl⟩)
    obtain ⟨σ, hσ, hσg⟩ := Subgroup.mem_map.1 hgH
    have hfix : σ⁻¹ * g ∈ E₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hxE : x ∈ E := hE₀E hx
      have h2 : σ x = g x := by
        have := congrArg (fun τ : E ≃ₐ[K] E => ((τ ⟨x, hxE⟩ : E) : HE.Cl K)) hσg
        simpa only [hres] using this
      show σ⁻¹ (g x) = x
      rw [← h2]
      show (σ⁻¹ * σ) x = x
      rw [inv_mul_cancel]
      rfl
    have h3 : σ⁻¹ * g ∈ N₁ := hE₀ hfix
    have : g = σ * (σ⁻¹ * g) := by group
    rw [this]
    exact N₁.mul_mem hσ h3

end G
end PadicSections
