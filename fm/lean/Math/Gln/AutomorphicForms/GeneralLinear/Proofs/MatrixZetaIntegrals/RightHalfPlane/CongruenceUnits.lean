import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.UnitBall
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.LocalFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

open GeneralLinearForms.Proofs₂.AsaiPeriod

section idx
variable {n : ℕ}
theorem exists_divNat_eq_and_modNat_eq (a b : Fin n) : ∃ i : Fin (n * n), i.divNat = a ∧ i.modNat = b := by
  refine ⟨finProdFinEquiv (a, b), ?_, ?_⟩
  · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  · exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
theorem sum_vec {α : Type} [AddCommMonoid α] (F : Fin n → Fin n → α) : ∑ i : Fin (n * n), F i.divNat i.modNat = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => rfl
theorem dot_vec {R : Type} [CommRing R] (Y : Matrix (Fin n) (Fin n) R) : (MatrixZetaIntegrals.vec Y - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1 = (Y - 1).trace := by
  unfold dotProduct
  have := sum_vec (fun a b => (Y a b - (1 : Matrix (Fin n) (Fin n) R) a b) * (1 : Matrix (Fin n) (Fin n) R) a b)
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.one_apply]
end idx

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def CongruenceUnits₂ (N : (Ad k)ˣ) : Set (G k n) := {y | ∀ v, gv v y ∈ KO v n ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v N.val‖}

theorem idele_component_ne_zero₂ (N : (Ad k)ˣ) (v : Pl k) : pv v N.val ≠ 0 := by
  intro h
  have : pv v (N.val * (N⁻¹).val) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul, h, zero_mul] at this
  exact zero_ne_one this
theorem component_idele_inv (N : (Ad k)ˣ) (v : Pl k) : pv v (N⁻¹).val = (pv v N.val)⁻¹ := by
  have : pv v (N.val * (N⁻¹).val) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul] at this
  exact eq_inv_of_mul_eq_one_right this
theorem pv_sub_one_entry_eq_gv_sub_one (v : Pl k) (y : G k n) (a b : Fin n) :
    pv v (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) = ((gv v y).val - 1) a b := by
  rw [map_sub, Matrix.sub_apply]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem integral_vec_sub_one_iff_norm_le (N : (Ad k)ˣ) (y : G k n) : (∀ i, IsIntegralAdele₂ ((N⁻¹).val * (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i))) ↔
    ∀ v a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v N.val‖ := by
  have key : ∀ v a b, ‖pv v ((N⁻¹).val * (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b))‖ ≤ 1 ↔
      ‖((gv v y).val - 1) a b‖ ≤ ‖pv v N.val‖ := fun v a b => by
    rw [map_mul, component_idele_inv, pv_sub_one_entry_eq_gv_sub_one, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (idele_component_ne_zero₂ N v)), mul_one]
  constructor
  · intro h v a b
    obtain ⟨i, rfl, rfl⟩ := exists_divNat_eq_and_modNat_eq a b
    exact (key v _ _).1 (h i v)
  · intro h i v
    exact (key v _ _).2 (h v _ _)

theorem mem_congruenceUnits_iff₂ (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {N : (Ad k)ˣ} (hS : ∀ v ∈ S, ‖pv v N.val‖ < 1) (y : G k n) :
    (y ∈ IntegralAwayFrom S ∧ ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i))) ↔ y ∈ CongruenceUnits₂ N := by
  rw [integral_vec_sub_one_iff_norm_le]
  constructor
  · rintro ⟨h1, h2⟩ v
    refine ⟨?_, h2 v⟩
    by_cases hv : v ∈ S
    · exact (hc.ko v _).2 fun a b => ⟨ent_le1 _ (hS v hv).le _ (h2 v) a b, inv_le1 _ (idele_component_ne_zero₂ N v) (hS v hv) _ (h2 v) a b⟩
    · exact h1 v hv
  · intro h
    exact ⟨fun v _ => (h v).1, fun v => (h v).2⟩

theorem norm_det_sub_one_le_of_mem_congruenceUnits (hc : AdelicGLComponentProperties k n) {N : (Ad k)ˣ} (hN : IsIntegralAdele₂ N.val) {y : G k n} (hy : y ∈ CongruenceUnits₂ N) (v : Pl k) :
    ‖pv v (GeneralLinearGroup.det y).val‖ = 1 ∧ ‖pv v ((GeneralLinearGroup.det y).val - 1)‖ ≤ ‖pv v N.val‖ ∧
    ‖pv v ((GeneralLinearGroup.det y).val - 1 - (y.val - 1).trace)‖ ≤ ‖pv v N.val‖ ^ 2 := by
  have e : pv v (GeneralLinearGroup.det y).val = (gv v y).val.det := localComponent_det₅ v y
  have ko := (hc.ko v _).1 (hy v).1
  have tr : pv v (y.val - 1).trace = ((gv v y).val - 1).trace := by
    rw [Matrix.trace, Matrix.trace, map_sum]
    exact Finset.sum_congr rfl fun a _ => pv_sub_one_entry_eq_gv_sub_one v y a a
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    have h1 := det_le (gv v y).val fun a b => (ko a b).1
    have h2 := det_le (gv v y).inv fun a b => (ko a b).2
    have h3 : (gv v y).val.det * (gv v y).inv.det = 1 := by rw [← Matrix.det_mul, (gv v y).val_inv, Matrix.det_one]
    have h4 : ‖(gv v y).val.det‖ * ‖(gv v y).inv.det‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (gv v y).val.det, norm_nonneg (gv v y).inv.det]
  · rw [map_sub, map_one, e]; exact norm_det_sub_one_le _ (idele_component_ne_zero₂ N v) (hN v) _ (hy v).2
  · rw [map_sub, map_sub, map_one, e, tr]; exact det_cong _ (idele_component_ne_zero₂ N v) (hN v) _ (hy v).2

end GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
