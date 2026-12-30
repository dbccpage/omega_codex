import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FixingFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.LevelField
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.AscentAlongTower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace TargetBaseGenusProof

open TowerGroupFixesBase TowerFixedFieldGalois LevelFunctionFieldProof GenusNonIsotrivialAscent

theorem targetBaseGenusNonIsotrivial_of (hG : PadicSections.G.GaloisTowerGroupIsProL) (hMoU : MoU) (hHw : FunctionFieldRiemannHurwitz) (hGE : NonHyperellipticDiagonalPair.GenEx) :
    TargetBaseGenusNonIsotrivial := by
  intro p l _ _ K _ _ k _ _ _ F F' _ _ _ _ F₀ F₀' A A' _ _ _ _ g' hlp hK hb hb' hKf hKf' hg hg2
    hMo d hd φ hov hop
  have hTw := hG k F' A' l ∅ hb'
  have hgal : IsGalois F' (TT k A' F' l) := hTw.1
  have hchar : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  let ρ' : PiG k A l F₀ →* RingAut (TT k A' F' l) := (PiG k A' l F₀').subtype.comp φ
  have hb'' : ∀ g : PiG k A l F₀, d g = 1 → ∀ x : F',
      ρ' g (algebraMap F' (TT k A' F' l) x) = algebraMap F' (TT k A' F' l) x := by
    intro g hg x
    refine fix_F hKf' (φ g : RingAut (TT k A' F' l)) (fun c => ?_) ((mem_fixingGroup_iff _).1 (φ g).2) x
    exact hov.1 g c c (by rw [hd g c, hg]; rfl)
  obtain ⟨J₀, hJ₀⟩ := hop
  have hc : ∀ σ : RingAut (TT k A' F' l),
      (∀ x : F', σ (algebraMap F' (TT k A' F' l) x) = algebraMap F' (TT k A' F' l) x) →
      (∀ y ∈ J₀, σ y = y) → ∃ g : PiG k A l F₀, d g = 1 ∧ ρ' g = σ := by
    intro σ hσ hJσ
    obtain ⟨g, hgF, hφ⟩ := hJ₀ ⟨σ, (mem_fixingGroup_iff σ).2 fun x _ => hσ x⟩ hσ hJσ
    refine ⟨g, ?_, congrArg Subtype.val hφ⟩
    ext c
    exact cT_injective l ((hd g c).symm.trans (hgF _))
  have hle := fix_le d ρ' hb'' J₀ hc (∅ : Set (TT k A' F' l))
  have hfdJ : FiniteDimensional F' (IntermediateField.adjoin F'
      ((J₀ : Set (TT k A' F' l)) ∪ (∅ : Set (TT k A' F' l)))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hfd : FiniteDimensional F'
      (IntermediateField.fixedField (GaloisImage₂ d ρ' hb'' (Sab d ρ' (∅ : Set (TT k A' F' l))))) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  letI : Algebra k (TT k A' F' l) := towerConstAlgebra l
  haveI : IsScalarTower k F' (TT k A' F' l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfx := fx_eq (p := p) d ρ' hb'' (∅ : Set (TT k A' F' l))
  have hl : ∀ N : Subgroup ((TT k A' F' l) ≃ₐ[F'] (TT k A' F' l)), N.Normal →
      IsOpen (N : Set ((TT k A' F' l) ≃ₐ[F'] (TT k A' F' l))) → ∃ a : ℕ, N.index = l ^ a :=
    hTw.2.2.2
  have hMoE := isNonIsotrivial_of_finite_extension p l (Fact.out : p.Prime) hl hMoU hHw hGE hb'.1 hb'.2.1 g' hg hg2 hMo _ _ hfd rfl
  obtain ⟨g₁, hg₁2, hg₁⟩ := gen_up hHw hGE hb'.1 hb'.2.1 g' hg hg2
    (IntermediateField.fixedField (GaloisImage₂ d ρ' hb'' (Sab d ρ' (∅ : Set (TT k A' F' l)))))
  show (∃ g'' ≥ 2, IsGenus k (fx k ρ' (Sab d ρ' ∅)) g'') ∧ IsNonIsotrivial k (fx k ρ' (Sab d ρ' ∅))
  rw [hfx]
  exact ⟨⟨g₁, by exact_mod_cast hg₁2, hg₁⟩, hMoE⟩

end TargetBaseGenusProof

end PadicSections.G.Mv
