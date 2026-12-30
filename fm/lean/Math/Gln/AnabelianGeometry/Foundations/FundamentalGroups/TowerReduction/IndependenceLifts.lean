import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.RangeStatement

noncomputable section

namespace PadicSections
namespace G

open B SpecialisationDatum GenusZeroSpecialisation HR

theorem reducedFixedElementLifts_holds : ReducedFixedElementLifts := by
  intro K _ p l n a u hl hn ha hu D d x hli
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i1
  by_contra hci1
  obtain ⟨i0, -, hmax⟩ := Finset.univ.exists_max_image (fun i => D.Ot.valuation (c i)) ⟨i1, Finset.mem_univ _⟩
  have hc0 : c i0 ≠ 0 := by
    intro h; apply hci1
    have h1 := hmax i1 (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact (Valuation.zero_iff _).1 (le_antisymm h1 zero_le)
  set c' : Fin d → RatFunc (HE.Cl K) := fun i => c i / c i0 with hc'
  have hc'O : ∀ i, c' i ∈ D.Ot := fun i => by
    rw [← D.Ot.valuation_le_one_iff]
    simp only [c', map_div₀]
    exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) zero_le
  have hw : ∀ i, algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (c' i) ∈ D.w :=
    fun i => SpecialisationGaussRingMembership.algebraMap_mem_datum_of_mem_gaussRing D _ (hc'O i)
  have hrel : ∑ i, algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (c' i) * (x i : MarkedLineTower l a) = 0 := by
    have : ∑ i, c' i • (x i : MarkedLineTower l a) = 0 := by
      simp only [c', div_eq_mul_inv, mul_comm (c _), mul_smul, ← Finset.smul_sum, hc, smul_zero]
    simpa [Algebra.smul_def] using this
  have hsum : ∑ i, (⟨_, hw i⟩ : D.w) * x i = 0 := by
    apply Subtype.ext
    rw [show ((∑ i, (⟨_, hw i⟩ : D.w) * x i : D.w) : MarkedLineTower l a) =
      ∑ i, algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (c' i) * (x i : MarkedLineTower l a) by simp, hrel]
    rfl
  choose r hr using fun i => SpecialisationGaussRingMembership.jOt D (c' i) (hw i)
  have h1 := congrArg (D.j.comp (IsLocalRing.residue D.w)) hsum
  simp only [map_sum, map_mul, RingHom.comp_apply, map_zero, hr] at h1
  have h2 := hli r (by simpa [Algebra.smul_def] using h1)
  have hone : (⟨_, hw i0⟩ : D.w) = 1 := Subtype.ext (by simp [c', div_self hc0])
  have hr0 := hr i0
  rw [hone, map_one, map_one, h2 i0, map_zero] at hr0
  exact one_ne_zero hr0

end G
end PadicSections
