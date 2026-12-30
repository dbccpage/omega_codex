import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GroupAlgebraProjector.SmithNormalForm
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GroupAlgebraProjector.Averaging

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open MonoidAlgebra Matrix

theorem exists_monoidAlgebra_matrix_scaled_projector {W G : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] (ϖ : W) (hϖ : Irreducible ϖ) [Group G] [Fintype G] {n : ℕ}
    (N : Submodule W (Fin n → MonoidAlgebra W G))
    (hN : ∀ v ∈ N, ∀ g : G, (fun c => v c * single g (1 : W)) ∈ N) :
    ∃ (P : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m : ℕ), P * P = ϖ ^ m • P ∧
      (∀ v ∈ N, P *ᵥ v = ϖ ^ m • v) ∧ ∀ v, P *ᵥ v ∈ N := by
  classical
  obtain ⟨D, p, hD, hpN, hpD⟩ := exists_linearMap_into_submodule_eq_smul N
  set Q := GroupAverageMap p with hQdef
  have hQN : ∀ v, Q v ∈ N := by
    intro v
    simp only [hQdef, GroupAverageMap, LinearMap.sum_apply, LinearMap.comp_apply]
    exact Submodule.sum_mem _ (fun g _ => hN _ (hpN _) g)
  have hQc : ∀ v ∈ N, Q v = ((Fintype.card G : W) * D) • v := by
    intro v hv
    have hv' : ∀ g : G, MonoidAlgebraMulRight (single g⁻¹ (1 : W)) v ∈ N := fun g => hN v hv g⁻¹
    simp only [hQdef, GroupAverageMap, LinearMap.sum_apply, LinearMap.comp_apply]
    simp only [hpD _ (hv' _), map_smul, monoidAlgebraMulRight_monoidAlgebraMulRight, single_mul_single, one_mul,
      inv_mul_cancel]
    have h1 : MonoidAlgebraMulRight (single (1 : G) (1 : W)) v = v := by
      funext c; simp [monoidAlgebraMulRight_apply, ← MonoidAlgebra.one_def]
    rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul W, smul_smul]
  let Pm : Matrix (Fin n) (Fin n) (MonoidAlgebra W G) := fun c d => Q (Pi.single d 1) c
  have hPm : ∀ v, Pm *ᵥ v = Q v := by
    intro v
    have hv : v = ∑ d, MonoidAlgebraMulRight (v d) (Pi.single d 1) := by
      funext c
      simp [monoidAlgebraMulRight_apply, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [hQdef, groupAverageMap_rm]
    funext c
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, monoidAlgebraMulRight_apply, Pm, hQdef]
  have cnz : (Fintype.card G : W) * D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hD
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible cnz hϖ
  let P : Matrix (Fin n) (Fin n) (MonoidAlgebra W G) := ((u⁻¹ : Wˣ) : W) • Pm
  have hP : ∀ v, P *ᵥ v = ((u⁻¹ : Wˣ) : W) • Q v := by
    intro v
    rw [Matrix.smul_mulVec, hPm]
  have hb : ∀ v ∈ N, P *ᵥ v = ϖ ^ m • v := by
    intro v hv
    rw [hP, hQc v hv, hu, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
  have hc : ∀ v, P *ᵥ v ∈ N := fun v => by rw [hP]; exact N.smul_mem _ (hQN v)
  refine ⟨P, m, ?_, hb, hc⟩
  ext c d
  have e1 : (P * P) c d = ((P * P) *ᵥ Pi.single d 1) c := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [e1, ← Matrix.mulVec_mulVec, hb _ (hc _), Matrix.smul_apply, Pi.smul_apply,
    Matrix.mulVec_single_one]
  rfl

end Hzk
end G
end PadicSections
