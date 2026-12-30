import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.GaloisConjugation

noncomputable section

open scoped Topology

namespace PadicSections
namespace G
namespace ProSigmaTower

variable {L LN T T' : Type} [Field L] [Field LN] [Field T] [Field T'] [Algebra L T] [Algebra LN T']

theorem isIntegral_symm_of_semilinear (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (a : T') (ha : IsIntegral LN a) :
    IsIntegral L (Th.symm a) := by
  obtain ⟨q, hq, hqa⟩ := ha
  refine ⟨q.map thL.symm.toRingHom, hq.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap L T).comp thL.symm.toRingHom = Th.symm.toRingHom.comp (algebraMap LN T') := by
    ext y
    simp [galConjMulEquiv_symm thL Th hTh]
  rw [hc]
  have h := Polynomial.hom_eval₂ q (algebraMap LN T') Th.symm.toRingHom a
  rw [hqa, map_zero] at h
  exact h.symm

theorem continuous_galConjMulEquiv (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) :
    Continuous (galConjMulEquiv thL Th hTh) := by
  apply continuous_of_continuousAt_one (galConjMulEquiv thL Th hTh).toMonoidHom
  intro U hU
  rw [MulEquiv.coe_toMonoidHom, map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E', hE', hsub⟩ := hU
  let b := Module.finBasis LN E'
  let s : Set T := Set.range fun i => Th.symm ((b i : E') : T')
  have hfin : Finite s := Set.finite_range _ |>.to_subtype
  have hint : ∀ x ∈ s, IsIntegral L x := by
    rintro _ ⟨i, rfl⟩
    apply isIntegral_symm_of_semilinear thL Th hTh
    exact (IsIntegral.of_finite LN (b i)).map (IsScalarTower.toAlgHom LN E' T')
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨IntermediateField.adjoin L s, IntermediateField.finiteDimensional_adjoin hint, ?_⟩
  intro σ hσ
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  have hb : ∀ i, galConjMulEquiv thL Th hTh σ ((b i : E') : T') = ((b i : E') : T') := by
    intro i
    rw [galConjMulEquiv_apply, hσ _ (IntermediateField.subset_adjoin L s ⟨i, rfl⟩), RingEquiv.apply_symm_apply]
  intro y hy
  have hr := congrArg (fun z : E' => (z : T')) (b.sum_repr ⟨y, hy⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hr
  rw [← hr, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MulEquiv.coe_toMonoidHom, map_smul, hb]

end ProSigmaTower
end G
end PadicSections
