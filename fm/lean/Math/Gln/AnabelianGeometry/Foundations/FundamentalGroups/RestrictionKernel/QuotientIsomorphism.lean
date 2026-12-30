import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.SinglePlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.ClosedNormalClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.CompactQuotient
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem tower_restriction_kernel : TowerRestrictionKernel₂ := tower_restriction_kernel_of_unramified towerUnramifiedOutside_holds

theorem tower_quotient_by_inertia_of_canonicalGenerator (hC : CanonicalGeneratorExistsUnique) : TowerQuotientByInertia := by
  intro k L A _ _ _ _ _ l S x z W r Wc de c hc ht hp hf hd
  obtain ⟨hT, hxS, hz, hWx, -, -, hcan, -⟩ := hd
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have hst : twStab W = (Subgroup.zpowers de).topologicalClosure :=
    (hC k L A l (insert x S) hB z hz W).2 de hcan
  have hJ : (sdJ (twSdDat l (insert x S) hc ht hp hf r de c) :
      Subgroup (towerGaloisGroup₂ k L A l (insert x S))) =
      (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure :=
    closure_normalClosure_singleton_eq_of_generator de (twStab W) hcan.1 hst
  refine ⟨hJ, ?_⟩
  have hle := proLTower_mono_places k L A l S (insert x S) (Set.subset_insert x S)
  have : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  have : IsGalois L (twT k L A l (insert x S)) := tower_isGalois k L A l (insert x S)
  have hker : (restrictNormalOfLE hle).ker =
      (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure := by
    ext g
    rw [MonoidHom.mem_ker, restrictNormalOfLE_ker,
      tower_restriction_kernel k L A l S (insert x S) hB (Set.subset_insert x S) g]
    change g ∈ (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) (insert x S)
      (insert x S \ S))).topologicalClosure ↔ _
    rw [closure_stabilizerUnionOver_eq_normalClosure hB hxS W hWx]
  have hK2 : (restrictNormalOfLE hle).ker = sdJ (twSdDat l (insert x S) hc ht hp hf r de c) :=
    hker.trans hJ.symm
  have : T2Space (towerGaloisGroup₂ k L A l S) := krullTopology_t2
  have : CompactSpace (towerGaloisGroup₂ k L A l (insert x S)) := hc
  obtain ⟨eb, heb⟩ := @exists_quotient_continuousMulEquiv_of_surjective (towerGaloisGroup₂ k L A l (insert x S)) (towerGaloisGroup₂ k L A l S) _ _ _ _ _ _ _
    (restrictNormalOfLE hle) (restrictNormalOfLE_cont hle) (restrictNormalOfLE_surj hle)
    (sdJ (twSdDat l (insert x S) hc ht hp hf r de c)) (sdJ_normal _) hK2
  refine ⟨eb, ?_⟩
  intro g y y' hy
  exact (congrArg (fun f : towerGaloisGroup₂ k L A l S => ((f y : twT k L A l S) : A)) (heb g)).trans
    (restrictNormalOfLE_spec' hle g y y' hy)

end G
end PadicSections

end
