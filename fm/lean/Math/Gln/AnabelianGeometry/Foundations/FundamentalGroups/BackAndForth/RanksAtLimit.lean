import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.OpenSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GenusTorsionTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TowerUnion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone

noncomputable section

namespace PadicSections
namespace G

open B NormalSubfieldRestriction

theorem finiteDimensional_fixedField_of_isOpen₂ {L E : Type} [Field L] [Field E] [Algebra L E] [IsGalois L E]
    (H : Subgroup (E ≃ₐ[L] E)) (hH : IsOpen (H : Set (E ≃ₐ[L] E))) :
    FiniteDimensional L (IntermediateField.fixedField H) := by
  obtain ⟨E₀, hfin, hE₀⟩ := (krullTopology_mem_nhds_one_iff L E _).1 (hH.mem_nhds H.one_mem)
  have hXE : IntermediateField.fixedField H ≤ E₀ := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E₀, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx σ (hE₀ hσ)
  exact Module.Finite.of_injective (IntermediateField.inclusion hXE).toLinearMap
    (IntermediateField.inclusion hXE).injective

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem towerGaloisGroup_res_surjective (hmo : TowerMonotoneRestrictionOnto) (hb : twBase k L A l) (S : Set (HPlace k L))
    [IsGalois L (twT k L A l Set.univ)] [Normal L (twT k L A l S)] :
    ∀ τ : towerGaloisGroup₂ k L A l S, ∃ σ : towerGaloisGroup₂ k L A l Set.univ,
      res (hmo k L A l S Set.univ hb (Set.subset_univ _)).1 σ = τ := by
  intro τ
  obtain ⟨g', hg'⟩ := (hmo k L A l S Set.univ hb (Set.subset_univ _)).2 τ
  exact ⟨g', AlgEquiv.ext fun y => Subtype.ext ((res_apply _ g' y).trans (hg' y _ rfl))⟩

theorem exists_fixedField_le_twT (hun : FullTowerEqUnion) (hb : twBase k L A l) (S : ℕ → Set (HPlace k L))
    (hS : ∀ j, S j ⊆ S (j + 1)) (hall : ∀ V, ∃ j, V ∈ S j)
    (hle : ∀ j, twT k L A l (S j) ≤ twT k L A l Set.univ)
    [IsGalois L (twT k L A l Set.univ)]
    (H : Subgroup (towerGaloisGroup₂ k L A l Set.univ)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l Set.univ))) :
    ∃ j, ∀ x : twT k L A l Set.univ, x ∈ IntermediateField.fixedField H →
      (x : A) ∈ twT k L A l (S j) := by
  have : FiniteDimensional L (IntermediateField.fixedField H) := finiteDimensional_fixedField_of_isOpen₂ H hH
  have : Algebra.IsSeparable L (IntermediateField.fixedField H) :=
    Algebra.isSeparable_tower_bot_of_isSeparable L _ (twT k L A l Set.univ)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L (IntermediateField.fixedField H)
  obtain ⟨j, hj⟩ := hun k L A l S hb hS hall (((α : twT k L A l Set.univ)) : A) (α : twT k L A l Set.univ).2
  refine ⟨j, fun x hx => ?_⟩
  have h1 : IntermediateField.adjoin L {α} ≤
      (IntermediateField.restrict (hle j)).comap (IntermediateField.fixedField H).val :=
    IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_restrict (hle j) _).2 hj)
  rw [hα] at h1
  have h2 := h1 (IntermediateField.mem_top (x := (⟨x, hx⟩ : IntermediateField.fixedField H)))
  exact (IntermediateField.mem_restrict (hle j) _).1 h2

end

section

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem res_comm_of_towerIsoLiesOver {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (hle : twT k L A l S ≤ twT k L A l Set.univ) (hle' : twT k' L' A' l S' ≤ twT k' L' A' l Set.univ)
    [IsGalois L (twT k L A l Set.univ)] [Normal L (twT k L A l S)]
    [IsGalois L' (twT k' L' A' l Set.univ)] [Normal L' (twT k' L' A' l S')]
    (alp : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ)
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') (hov : towerIsoLiesOver alp al) (g : towerGaloisGroup₂ k L A l Set.univ) :
    res hle' (alp g) = al (res hle g) := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [res_apply]
  refine hov g (res hle g) (fun z hp h => ?_) y _ y.2
  rw [res_apply]

theorem limitRanks_ker {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (hle : twT k L A l S ≤ twT k L A l Set.univ) (hle' : twT k' L' A' l S' ≤ twT k' L' A' l Set.univ)
    [IsGalois L (twT k L A l Set.univ)] [Normal L (twT k L A l S)]
    [IsGalois L' (twT k' L' A' l Set.univ)] [Normal L' (twT k' L' A' l S')]
    (alp : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ)
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') (hov : towerIsoLiesOver alp al)
    (H : Subgroup (towerGaloisGroup₂ k L A l Set.univ))
    (hker : ∀ σ : towerGaloisGroup₂ k L A l Set.univ, (∀ y : twT k L A l S, σ ⟨y, hle y.2⟩ = ⟨y, hle y.2⟩) → σ ∈ H)
    (σ : towerGaloisGroup₂ k' L' A' l Set.univ)
    (hσ : ∀ y : twT k' L' A' l S', σ ⟨y, hle' y.2⟩ = ⟨y, hle' y.2⟩) :
    σ ∈ H.map alp.toMulEquiv.toMonoidHom := by
  have h1 : res hle' σ = 1 := by
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    rw [res_apply]
    exact congrArg Subtype.val (hσ y)
  have h2 : al (res hle (alp.symm σ)) = al 1 := by
    rw [← res_comm_of_towerIsoLiesOver hle hle' alp al hov, ContinuousMulEquiv.apply_symm_apply, map_one]
    exact h1
  have h3 : res hle (alp.symm σ) = 1 := al.injective h2
  refine ⟨alp.symm σ, hker _ fun y => Subtype.ext ?_, alp.apply_symm_apply σ⟩
  have := congrArg Subtype.val (AlgEquiv.congr_fun h3 y)
  rw [res_apply] at this
  exact this

theorem limitRanks_ranks {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') (p : ℕ) (Hj : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : letI := layerConstantAlgebra Hj
      letI := layerConstantAlgebra (Hj.map al.toMulEquiv.toMonoidHom)
      (∀ g : ℤ, IsGenus k (towerLayerField Hj) g ↔ IsGenus k' (towerLayerField (Hj.map al.toMulEquiv.toMonoidHom)) g) ∧
      Nat.card (Pic0Tors k (towerLayerField Hj) p) =
        Nat.card (Pic0Tors k' (towerLayerField (Hj.map al.toMulEquiv.toMonoidHom)) p) ∧
      Nat.card (Pic0Tors k (towerLayerField Hj) l) =
        Nat.card (Pic0Tors k' (towerLayerField (Hj.map al.toMulEquiv.toMonoidHom)) l))
    (H : Subgroup (towerGaloisGroup₂ k L A l Set.univ)) (H' : Subgroup (towerGaloisGroup₂ k' L' A' l Set.univ))
    (e : towerLayerField H ≃ₐ[L] towerLayerField Hj) (e' : towerLayerField H' ≃ₐ[L'] towerLayerField (Hj.map al.toMulEquiv.toMonoidHom)) :
    letI := layerConstantAlgebra H
    letI := layerConstantAlgebra H'
    (∀ g : ℤ, IsGenus k (towerLayerField H) g ↔ IsGenus k' (towerLayerField H') g) ∧
    Nat.card (Pic0Tors k (towerLayerField H) p) = Nat.card (Pic0Tors k' (towerLayerField H') p) ∧
    Nat.card (Pic0Tors k (towerLayerField H) l) = Nat.card (Pic0Tors k' (towerLayerField H') l) :=
  ⟨fun g => (isGenus_iff_of_algEquiv (k := k) e g).trans
      ((hR.1 g).trans (isGenus_iff_of_algEquiv (k := k') e' g).symm),
    (card_pic0Tors_eq_of_algEquiv (k := k) e p).trans (hR.2.1.trans (card_pic0Tors_eq_of_algEquiv (k := k') e' p).symm),
    (card_pic0Tors_eq_of_algEquiv (k := k) e l).trans (hR.2.2.trans (card_pic0Tors_eq_of_algEquiv (k := k') e' l).symm)⟩

end

theorem limitPreservesRanks_of (hgal : GaloisTowerGroupIsProL) (hmo : TowerMonotoneRestrictionOnto) (hun : FullTowerEqUnion) :
    LimitPreservesRanks := by
  intro hrk k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l C al' hov p hp H hH
  obtain ⟨hk, hk', hL, hL', hA, hAL, hA', hAL', hl, hl', hlp, -⟩ := C.mat 0
  have hb : twBase k L A l := ⟨hk, hL, hA, hAL, hlp, hl⟩
  have hb' : twBase k' L' A' l := ⟨hk', hL', hA', hAL', hlp, hl'⟩
  have := (hgal k L A l Set.univ hb).1
  have := (hgal k' L' A' l Set.univ hb').1
  have hle : ∀ j, twT k L A l (C.S j) ≤ twT k L A l Set.univ :=
    fun j => (hmo k L A l (C.S j) Set.univ hb (Set.subset_univ _)).1
  have hle' : ∀ j, twT k' L' A' l (C.S' j) ≤ twT k' L' A' l Set.univ :=
    fun j => (hmo k' L' A' l (C.S' j) Set.univ hb' (Set.subset_univ _)).1
  obtain ⟨j, hsub⟩ := exists_fixedField_le_twT hun hb C.S C.mono C.all hle H hH
  have := (hgal k L A l (C.S j) hb).1
  have := (hgal k' L' A' l (C.S' j) hb').1
  obtain ⟨hker, hopen⟩ := OpenSubgroupFixedField.stage (hle j) (towerGaloisGroup_res_surjective hmo hb (C.S j)) H hH hsub
  have hcomm := res_comm_of_towerIsoLiesOver (hle j) (hle' j) al' (C.al j) (hov j)
  have hker' := limitRanks_ker (hle j) (hle' j) al' (C.al j) (hov j) H hker
  have hmapeq : (H.map al'.toMulEquiv.toMonoidHom).map (res (hle' j)) =
      (H.map (res (hle j))).map (C.al j).toMulEquiv.toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext fun g => hcomm g
  have hR := hrk k L A k' L' A' l (C.S j) (C.S' j) (C.Q j) (C.ph j) (C.ps j) (C.al j) (C.mat j)
    p hp _ hopen
  have e : towerLayerField H ≃ₐ[L] towerLayerField (H.map (res (hle j))) :=
    OpenSubgroupFixedField.eqv _ _ (fix_iff (hle j) H hker)
  have e' : towerLayerField (H.map al'.toMulEquiv.toMonoidHom) ≃ₐ[L']
      towerLayerField ((H.map (res (hle j))).map (C.al j).toMulEquiv.toMonoidHom) :=
    OpenSubgroupFixedField.eqv _ _ (fun x => by rw [← hmapeq]; exact fix_iff (hle' j) _ hker' x)
  exact limitRanks_ranks (C.al j) p _ hR H _ e e'

theorem limitPreservesRanks_holds : LimitPreservesRanks :=
  limitPreservesRanks_of galois_towerGroup_isProL towerMonotoneRestrictionOnto_holds fullTowerEqUnion_holds

end G
end PadicSections

end
