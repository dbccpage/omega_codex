import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.CharacterBoundDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.FixingDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.CharacterCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.CharacterBoundCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.GaloisResidueSubextension

noncomputable section

namespace PadicSections
namespace G

open B

theorem reducedSurjectionHasInverse_of_count_of_fixer (hC : ReducedTowerCharacterCountLe) (hF : ReducedTowerFixerOfReductionsTrivial) :
    ReducedSurjectionHasInverse := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC0 hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb hin ρ hρc hρs hcomp π hπ
  have hcnt := hC hTr hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW hS Sb hCb
  have := isGalois_proLTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)
  have := isGalois_proLTower k₁ L A l (Set.range S)
  obtain ⟨_, _⟩ := compact_totallyDisconnected_towerGroup (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)
  have hsep := exists_openNormal_notMem_index_pow (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l hl (Set.range Sb)
  have hinj : Function.Injective ρ := by
    refine injective_of_card_characters_le l hl hsep ρ hρc hρs ?_
    intro H Hb hHo hHbo hidx
    obtain ⟨hf, hle⟩ := hcnt H hHo
    refine ⟨hf, ?_⟩
    rw [hG.1 Hb hHbo, ← hidx]
    exact hle
  obtain ⟨be, hbe⟩ := exists_continuousMulEquiv_rightInverse ρ hρc hρs hinj
  refine ⟨?_, be, hbe⟩
  refine mem_residue_range_of_fixed_only_by_one_via_galois W (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)))
    (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) hin ?_ ?_
  · intro x
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨⟨algebraMap L (twT k₁ L A l (Set.range S)) b, b.2⟩,
      residue_algebraMap_eq_residueHom W (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))) b⟩
  · intro τ hτ
    exact hF hTr hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW hS Sb hCb hin ρ hρc hρs
      hcomp π hπ hinj τ hτ

end G
end PadicSections
