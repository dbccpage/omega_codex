import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Multiplicativity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {K : Type} [NormedCommRing K]

theorem isUnit_and_exists_inv_of_oneUnit (hN1 : N1) (C : Ce K) {u : K} (hu : U1 u) : IsUnit u ∧ ∃ v, ‖v‖ ≤ 1 ∧ u * v = 1 := by
  obtain ⟨v, hv1, hv2, -⟩ := (hN1 K C).1 u hu
  have : IsUltrametricDist K := C.um.1
  have hu' : ‖u - 1‖ < 1 := hu
  refine ⟨⟨⟨u, v, hv2, by rw [mul_comm]; exact hv2⟩, rfl⟩, v, ?_, hv2⟩
  exact (norm_le_max_norm_sub v 1).trans (max_le (hv1.trans hu'.le) C.um.2.2.1)

theorem oneUnit_norm_le_one (C : Ce K) {u : K} (hu : U1 u) : ‖u‖ ≤ 1 := by
  have : IsUltrametricDist K := C.um.1
  have hu' : ‖u - 1‖ < 1 := hu
  exact (norm_le_max_norm_sub u 1).trans (max_le hu'.le C.um.2.2.1)

theorem norm_pow_le_one_of_norm_le_one₅ (C : Ce K) {u : K} (hu : ‖u‖ ≤ 1) (k : ℕ) : ‖u ^ k‖ ≤ 1 := by
  induction k with
  | zero => simpa using C.um.2.2.1
  | succ k ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (u ^ k), norm_nonneg u])

theorem norm_mul_sub_one_le_max₂ (C : Ce K) {u v : K} (hu : U1 u) (hv : U1 v) : ‖u * v - 1‖ ≤ max ‖u - 1‖ ‖v - 1‖ := by
  have : IsUltrametricDist K := C.um.1
  have hv' : ‖v - 1‖ < 1 := hv
  have e : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by ring
  rw [e]
  have h1 : ‖(u - 1) * (v - 1)‖ ≤ ‖u - 1‖ :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (u - 1), norm_nonneg (v - 1)])
  exact ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (h1.trans (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)

theorem oneUnit_mul_oneUnit (C : Ce K) {u v : K} (hu : U1 u) (hv : U1 v) : U1 (u * v) :=
  lt_of_le_of_lt (norm_mul_sub_one_le_max₂ C hu hv) (max_lt hu hv)

theorem class_eq_zero_of_mem_A_or_B (hN1 : N1) (C : Ce K) {a : K} (ha : U1 a) (hab : a ∈ C.A ∨ a ∈ C.B) : C.cl a = 0 := by
  have hu := (isUnit_and_exists_inv_of_oneUnit hN1 C ha).1
  unfold Ce.cl
  rw [dif_pos hu, QuotientAddGroup.eq_zero_iff]
  refine AddSubgroup.subset_closure ?_
  simp only [Set.mem_setOf_eq, toMul_ofMul, IsUnit.unit_spec]
  exact ⟨ha, hab⟩

theorem class_mem_of_norm_sub_one_le (C : Ce K) {u : K} (hu : U1 u) {ρ : ℝ} (h : ‖u - 1‖ ≤ ρ) : C.cl u ∈ C.G ρ :=
  AddSubgroup.subset_closure ⟨u, ⟨hu, h⟩, rfl⟩

theorem oneUnit_and_class_sub_mem_of_near (hN1 : N1) (C : Ce K) {v w : K} (hv : U1 v) {ρ : ℝ} (hρ1 : ρ < 1) (h : ‖w - v‖ ≤ ρ) :
    U1 w ∧ C.cl w - C.cl v ∈ C.G ρ := by
  have : IsUltrametricDist K := C.um.1
  obtain ⟨hvu, v1, hv1, hvv⟩ := isUnit_and_exists_inv_of_oneUnit hN1 C hv
  have he : ‖v1 * (w - v)‖ ≤ ρ := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg v1, norm_nonneg (w - v)])
  have hw : w = v * (1 + v1 * (w - v)) := by linear_combination (-(w - v)) * hvv
  have he1 : U1 (1 + v1 * (w - v)) := by
    show ‖1 + v1 * (w - v) - 1‖ < 1
    rw [add_sub_cancel_left]; exact he.trans_lt hρ1
  have hu1 := (isUnit_and_exists_inv_of_oneUnit hN1 C he1).1
  have hcl := ((hN1 K C).2.1 v (1 + v1 * (w - v)) hvu hu1).1
  refine ⟨?_, ?_⟩
  · rw [hw]; exact oneUnit_mul_oneUnit C hv he1
  · rw [hw, hcl, add_sub_cancel_left]
    exact class_mem_of_norm_sub_one_le C he1 (by rw [add_sub_cancel_left]; exact he)

theorem class_pow_of_oneUnit (hN1 : N1) (C : Ce K) {u : K} (hu : U1 u) (k : ℕ) : C.cl (u ^ k) = k • C.cl u := by
  have hU := (isUnit_and_exists_inv_of_oneUnit hN1 C hu).1
  induction k with
  | zero =>
    simp only [pow_zero, zero_smul]
    have h1 : U1 (1 : K) := by show ‖(1 : K) - 1‖ < 1; simp
    exact class_eq_zero_of_mem_A_or_B hN1 C h1 (Or.inl C.A.one_mem)
  | succ k ih =>
    rw [pow_succ, ((hN1 K C).2.1 _ _ (hU.pow k) hU).1, ih, succ_nsmul]
end
end PadicSections.G.LocalCurveModels
