import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ColumnAverageEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm bound act_cont moderateGrowth_act avg_sum co_cont)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem last_last_ne_zero_of_centreMirabolic {R : Type} [Field R] {x : GL (Fin (m + 1)) R} (h : HasLastRowZeroOffDiagonal x) : x.val (Fin.last m) (Fin.last m) ≠ 0 := by
  intro e
  have h1 : (x.val * x.inv) (Fin.last m) (Fin.last m) = 1 := by rw [x.val_inv]; simp
  rw [Matrix.mul_apply] at h1
  rw [Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · intro b _
    by_cases hb : b = Fin.last m
    · rw [hb, e, zero_mul]
    · rw [h b (Fin.val_lt_last hb), zero_mul]

theorem mirabolic_scalar_inv_mul_of_centreMirabolic {R : Type} [Field R] {x : GL (Fin (m + 1)) R} (h : HasLastRowZeroOffDiagonal x) :
    IsUnipotentFromRow m ((blockScalarDiagonal (m + 1) (Units.mk0 _ (last_last_ne_zero_of_centreMirabolic h)))⁻¹ * x) := by
  intro a b ha hb
  have ea : a = Fin.last m := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
  subst ea
  show ((diagonal fun a : Fin (m + 1) => if a.val < m + 1 then
    ((Units.mk0 _ (last_last_ne_zero_of_centreMirabolic h))⁻¹ : Rˣ).val else 1) * x.val) (Fin.last m) b = _
  rw [Matrix.diagonal_mul, if_pos (by simp)]
  by_cases e : Fin.last m = b
  · rw [if_pos e, ← e]; simp [last_last_ne_zero_of_centreMirabolic h]
  · rw [if_neg e, h b (Fin.val_lt_last (Ne.symm e)), mul_zero]

theorem mirabolic_of_components {n : ℕ} {p : ℕ} {g : G k n} (h0 : IsUnipotentFromRow p (glInfiniteComponent g)) (hv : ∀ v, IsUnipotentFromRow p (gv v g)) : IsUnipotentFromRow p g := by
  intro a b ha hb
  refine GeneralLinearForms.Proofs₂.AdeleNormBasics.ext' _ _ ?_ fun v => ?_
  · refine (h0 a b ha hb).trans ?_
    split_ifs <;> simp
  · refine (hv v a b ha hb).trans ?_
    split_ifs <;> simp

theorem dec (c : St_cmp) (hM : St_mat) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)) :
    ∃ p x z : G k (m + 1), IsTrivialOffPlaces S p ∧ IsUnipotentFromRow m p ∧ Ofs S x ∧ IsTrivialOffPlaces S z ∧ (∀ y, z * y = y * z) ∧ g = p * x * z := by
  have C := c k (m + 1)
  have fin : ∀ f : ∀ v : Pl k, GL (Fin (m + 1)) (v.adicCompletion k), (∀ v ∉ S, f v = 1) →
      ∀ᶠ v in cofinite, f v ∈ KO v (m + 1) := fun f hf => by
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => ?_)
    by_contra h
    exact hv (by rw [hf v h]; exact one_mem _)
  let fz : ∀ v : Pl k, GL (Fin (m + 1)) (v.adicCompletion k) := fun v =>
    if h : v ∈ S then blockScalarDiagonal (m + 1) (Units.mk0 _ (last_last_ne_zero_of_centreMirabolic (hg v h))) else 1
  obtain ⟨z, z0, zv⟩ := C.ex 1 fz (fin fz fun v hv => dif_neg hv)
  obtain ⟨p, p0, pv'⟩ := C.ex 1 (fun v => if v ∈ S then (fz v)⁻¹ * gv v g else 1) (fin _ fun v hv => if_neg hv)
  obtain ⟨x, x0, xv⟩ := C.ex (glInfiniteComponent g) (fun v => if v ∈ S then 1 else gv v g) (by
    filter_upwards [C.ae g] with v hv
    split_ifs
    · exact one_mem _
    · exact hv)
  refine ⟨p, x, z, ⟨p0, fun v hv => by rw [pv', if_neg (by simpa using hv)]⟩, ?_,
    fun u hu => by rw [xv, if_pos hu], ⟨z0, fun v hv => by rw [zv]; exact dif_neg (by simpa using hv)⟩,
    fun y => ?_, ?_⟩
  · refine mirabolic_of_components (by rw [p0]; exact ((hM _ _).qs m).1) fun v => ?_
    rw [pv']
    by_cases h : v ∈ S
    · rw [if_pos h]
      have : fz v = blockScalarDiagonal (m + 1) (Units.mk0 _ (last_last_ne_zero_of_centreMirabolic (hg v h))) := dif_pos h
      rw [this]; exact mirabolic_scalar_inv_mul_of_centreMirabolic (hg v h)
    · rw [if_neg h]; exact ((hM _ _).qs m).1
  · refine C.ext _ _ (by rw [map_mul, map_mul, z0, one_mul, mul_one]) fun v => ?_
    rw [map_mul, map_mul, zv]
    by_cases h : v ∈ S
    · have : fz v = blockScalarDiagonal (m + 1) (Units.mk0 _ (last_last_ne_zero_of_centreMirabolic (hg v h))) := dif_pos h
      rw [this]; exact GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.scalarMatrix_commute_left _ _
    · have : fz v = 1 := dif_neg h
      rw [this, one_mul, mul_one]
  · refine C.ext _ _ (by rw [map_mul, map_mul, z0, p0, x0, one_mul, mul_one]) fun v => ?_
    rw [map_mul, map_mul, zv, pv', xv]
    by_cases h : v ∈ S
    · rw [if_pos h, if_pos h, mul_one]
      have : fz v = blockScalarDiagonal (m + 1) (Units.mk0 _ (last_last_ne_zero_of_centreMirabolic (hg v h))) := dif_pos h
      rw [this, mul_assoc, ← GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.scalarMatrix_commute_left, inv_mul_cancel_left]
    · have : fz v = 1 := dif_neg h
      rw [if_neg h, if_neg h, this, one_mul, mul_one]

end GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
