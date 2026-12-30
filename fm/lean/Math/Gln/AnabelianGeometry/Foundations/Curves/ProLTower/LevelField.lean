import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.KernelFixedField
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FiniteExtensionFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace LevelFunctionFieldProof

open TowerFixedFieldGalois

theorem fx_eq {p l : ℕ} {K k F A : Type} [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F]
    [Field A] [Algebra F A] {G : Type} [Group G] (d : G →* (k ≃ₐ[K] k))
    (ρ : G →* RingAut (TT k A F l))
    (hb' : ∀ g : G, d g = 1 → ∀ x : F,
      ρ g (algebraMap F (TT k A F l) x) = algebraMap F (TT k A F l) x) (J : Set (TT k A F l)) :
    letI : Algebra k (TT k A F l) := towerConstAlgebra l
    haveI : IsScalarTower k F (TT k A F l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    fx k ρ (Sab d ρ J) =
      (IntermediateField.fixedField (GaloisImage₂ d ρ hb' (Sab d ρ J))).restrictScalars k := by
  letI : Algebra k (TT k A F l) := towerConstAlgebra l
  haveI : IsScalarTower k F (TT k A F l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hS : Sab d ρ J ≤ d.ker := fun g hg => ((mem_Sab d ρ J g).1 hg).1
  have h1 := fixedSet_eq_fixedField d ρ hb' (Sab d ρ J) hS
  apply le_antisymm
  · rw [fx, IntermediateField.adjoin_le_iff, h1]
    intro x hx
    exact hx
  · intro x hx
    apply IntermediateField.subset_adjoin
    rw [h1]
    exact hx

theorem towerLevelIsFunctionField_of (hG : PadicSections.G.GaloisTowerGroupIsProL) : TowerLevelIsFunctionField := by
  intro p l _ _ K _ _ k _ _ _ F _ _ A _ _ G _ d ρ hH J
  obtain ⟨hlp, hK, hb, ha, hbk, ⟨J₀, hc⟩, hlift⟩ := hH
  have hTw := hG k F A l ∅ hb
  have hgal : IsGalois F (TT k A F l) := hTw.1
  have hb' : ∀ g : G, d g = 1 → ∀ x : F,
      ρ g (algebraMap F (TT k A F l) x) = algebraMap F (TT k A F l) x := hbk
  have hle := fix_le d ρ hb' J₀ hc (J : Set (TT k A F l))
  have hfdJ : FiniteDimensional F (IntermediateField.adjoin F
      ((J₀ : Set (TT k A F l)) ∪ (J : Set (TT k A F l)))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hfd : FiniteDimensional F (IntermediateField.fixedField (GaloisImage₂ d ρ hb' (Sab d ρ (J : Set _)))) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  letI : Algebra k (TT k A F l) := towerConstAlgebra l
  have : IsScalarTower k F (TT k A F l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [fx_eq (p := p) d ρ hb' (J : Set (TT k A F l))]
  exact LevelFunctionFieldAlgebraic.isFunField_of_finiteDimensional₂ hb.1 hb.2.1 _

end LevelFunctionFieldProof

end PadicSections.G.Mv
