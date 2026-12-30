import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

theorem exists_galois_isPGroup_layer_ge (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (B.HPlace k L)) (N' : IntermediateField L (twT k L A l S))
    [FiniteDimensional L N'] :
    ∃ N'' : IntermediateField L (twT k L A l S), N' ≤ N'' ∧ FiniteDimensional L N'' ∧
      IsGalois L N'' ∧ IsPGroup l (N'' ≃ₐ[L] N'') := by
  classical
  haveI := isGalois_proLTower k L A l S
  let N'' := IntermediateField.normalClosure L N' (twT k L A l S)
  haveI : Algebra.IsSeparable L N'' := Algebra.IsSeparable.of_algHom (F := L) (E := N'') (E' := twT k L A l S)
    (IntermediateField.val N'')
  haveI : IsGalois L N'' := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  refine ⟨N'', IntermediateField.le_normalClosure N', inferInstance, inferInstance, fun τ => ?_⟩
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := N'')
    (E := twT k L A l S) τ
  let bs := Module.finBasis L N''
  let t : Finset (twT k L A l S) := Finset.univ.image (fun i => (bs i : twT k L A l S))
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k L A l S t
  refine ⟨b, ?_⟩
  rw [← hg, ← map_pow]
  refine AlgEquiv.ext (fun x => (algebraMap N'' (twT k L A l S)).injective ?_)
  show algebraMap N'' _ (AlgEquiv.restrictNormal (g ^ l ^ b) N'' x) = algebraMap N'' _ x
  rw [AlgEquiv.restrictNormal_commutes]
  have hbs : ∀ i, (g ^ (l ^ b)) (bs i : twT k L A l S) = bs i := fun i =>
    hb _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  conv_lhs => rw [← bs.sum_repr x]
  conv_rhs => rw [← bs.sum_repr x]
  simp only [map_sum, map_smul, IntermediateField.algebraMap_apply, IntermediateField.coe_sum,
    IntermediateField.coe_smul]
  exact Finset.sum_congr rfl (fun i _ => by rw [hbs])
