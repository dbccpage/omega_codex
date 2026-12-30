import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.LevelField
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.UniformizerAscent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace LevelParameterProof

open TowerFixedFieldGalois LevelFunctionFieldProof GenusNonIsotrivialAscent PlaceBelowLevel UniformizerAscent

theorem levelParametersPreserved_of (hG : PadicSections.G.GaloisTowerGroupIsProL) (hU : PadicSections.G.TowerUnramifiedOutside) : LevelParametersPreserved := by
  intro p l _ _ K _ _ k _ _ _ F _ _ A _ _ G _ d ρ hH J
  obtain ⟨hlp, hK, hb, ha, hbk, ⟨J₀, hc⟩, hlift⟩ := hH
  have hTw := hG k F A l ∅ hb
  have hgal : IsGalois F (TT k A F l) := hTw.1
  have hkc : IsAlgClosed k := hb.1
  have hb' : ∀ g : G, d g = 1 → ∀ x : F,
      ρ g (algebraMap F (TT k A F l) x) = algebraMap F (TT k A F l) x := hbk
  letI : Algebra k (TT k A F l) := towerConstAlgebra l
  haveI : IsScalarTower k F (TT k A F l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfdS : ∀ S : Set (TT k A F l), S.Finite →
      FiniteDimensional F (IntermediateField.fixedField (GaloisImage₂ d ρ hb' (Sab d ρ S))) := by
    intro S hS
    have := hS.to_subtype
    have hle := fix_le d ρ hb' J₀ hc S
    have hfdJ : FiniteDimensional F (IntermediateField.adjoin F
        ((J₀ : Set (TT k A F l)) ∪ (S : Set (TT k A F l)))) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have key : ∀ (X₀ X₁ : IntermediateField k (TT k A F l)) (E₀ E₁ : IntermediateField F (TT k A F l)),
      FiniteDimensional F E₀ → FiniteDimensional F E₁ →
      X₀ = E₀.restrictScalars k → X₁ = E₁.restrictScalars k →
      ∀ (hle : X₀ ≤ X₁) (W : HPlace k X₁) (V : HPlace k X₀) (t : X₀),
        W.1.comap (IntermediateField.inclusion hle).toRingHom = V.1 → IsUnif V t →
          IsUnif W (IntermediateField.inclusion hle t) := by
    intro X₀ X₁ E₀ E₁ hf0 hf1 h0 h1
    subst h0 h1
    intro hle W V t hWV ht
    let V₀ := placeBelowTowerLevel E₁ W
    obtain ⟨t₀, ht₀⟩ := (PadicSections.V.CBaseT_base k F hb.2.1).2.1 V₀
    have hW := param_at hU hb E₁ W V₀ rfl t₀ ht₀
    have hV0 : V.1.comap (aE (k := k) E₀).toRingHom = V₀.1 := by
      rw [← hWV, ValuationSubring.comap_comap]
      rfl
    have hV := param_at hU hb E₀ V V₀ hV0 t₀ ht₀
    have he : IntermediateField.inclusion hle (aE (k := k) E₀ t₀) = aE (k := k) E₁ t₀ := rfl
    exact unif_up (IntermediateField.inclusion hle).toRingHom V W hWV t (aE (k := k) E₀ t₀) ht hV
      (he ▸ hW)
  have h1 := fx_eq (p := p) d ρ hb' (J : Set (TT k A F l))
  have h0' := fx_eq (p := p) d ρ hb' (∅ : Set (TT k A F l))
  exact key _ _ _ _ (hfdS ∅ Set.finite_empty) (hfdS _ J.finite_toSet) h0' h1

end LevelParameterProof

end PadicSections.G.Mv
