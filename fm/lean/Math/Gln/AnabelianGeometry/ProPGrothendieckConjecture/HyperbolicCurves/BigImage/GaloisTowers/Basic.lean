import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GaloisExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem exists_algebraic_base_sp_of_gt : ∀ (n : ℕ) (K : Type) [Field K], IsGaloisTowerOverSubPadic p n K → ∃ (k : Type) (_ : Field k) (_ : Algebra k K), Algebra.IsAlgebraic k K ∧ ProPGrothendieck.IsSubPadic p k
  | 0, K, _, h => ⟨K, _, _, inferInstance, h⟩
  | n + 1, K, _, ⟨k, _, _, _, h⟩ => by
    obtain ⟨F, _, _, a, s⟩ := exists_algebraic_base_sp_of_gt n k h
    let _ : Algebra F K := ((algebraMap k K).comp (algebraMap F k)).toAlgebra
    have : IsScalarTower F k K := .of_algebraMap_eq fun _ => rfl
    exact ⟨F, _, _, .trans F k K, s⟩
theorem charZero_of_gt {n : ℕ} {K : Type} [Field K] (h : IsGaloisTowerOverSubPadic p n K) : CharZero K := by
  obtain ⟨k, _, _, -, F, _, _, _, ⟨j⟩⟩ := exists_algebraic_base_sp_of_gt n K h
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  have := j.charZero
  exact charZero_of_injective_algebraMap (algebraMap k K).injective
theorem gt_of_fg_extension : ∀ (n : ℕ) (K K' : Type) [Field K] [Field K'] [Algebra K K'], IsGaloisTowerOverSubPadic p n K → (⊤ : IntermediateField K K').FG → IsGaloisTowerOverSubPadic p n K'
  | 0, K, K', _, _, _, h, f => OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K K' h f
  | n + 1, K, K', _, _, _, ⟨k, _, _, _, h⟩, ⟨s, hs⟩ => by
    have := charZero_of_gt h
    let _ : Algebra k K' := ((algebraMap K K').comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K K' := .of_algebraMap_eq fun _ => rfl
    let L := adjoin k (s : Set K')
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    refine ⟨L, _, _, isGalois_of_adjoin_range_eq_top (k := k) (K := K) (eq_top_iff.2 fun z _ => ?_), gt_of_fg_extension n k L h (fg_top_iff.2 (essFiniteType_iff.2 ⟨s, rfl⟩))⟩
    exact (adjoin_le_iff (T := (adjoin L (Set.range (algebraMap K K'))).toSubfield.toIntermediateField fun c => subset_adjoin L _ ⟨c, rfl⟩)).2
      (fun y o => IntermediateField.algebraMap_mem _ (⟨y, subset_adjoin _ _ o⟩ : L)) (hs.ge trivial)
theorem galois_tower_basic_holds : GT' := fun _ n _ K K' _ _ _ h => ⟨⟨K, _, _, inferInstance, h⟩, gt_of_fg_extension n K K' h, exists_algebraic_base_sp_of_gt n K h⟩
end ProPGrothendieck.HyperbolicCurves
