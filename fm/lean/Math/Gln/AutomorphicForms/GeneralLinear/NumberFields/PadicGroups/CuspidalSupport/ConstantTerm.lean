import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.OpenCell

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.LocalBijection hiding lower

namespace ConstantTermBounds
open BaireCategoryBalls
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m₁ m₂ : ℕ} {L : Place v} {φ : GLv v (m₁ + m₂) → ℂ}

theorem integrable (h : φ ∈ compacts L _) (a b) : Integrable (fun x => φ (bl a b * lower x)) (muM L.μ m₂ m₁) := by
  obtain ⟨C, c, d⟩ := h.2
  obtain ⟨_, _, r, -, -, e⟩ := bounds (c.inter_right (isClosed_eq continuous_corner.matrix_det (continuous_const (y := b.val.det))))
    fun g i j => (GeneralLinearGroup.det b).ne_zero (i.2.symm.trans j)
  exact integrable_of_bound L (continuous_at h _) fun x i => have ⟨u, j, k⟩ := d _ i; (e u a b x j ⟨k, det_cell j⟩).2.2
theorem constant_right (φ : GLv v (m₁ + m₂) → ℂ) (a b a' b') : constant L (fun g => φ (g * bl a' b')) a b = modulus a' b' * constant L φ (a * a') (b * b') := by
  have : absDet b'⁻¹ (-m₁) * absDet a' (-m₂) = modulus a' b' * modulus a' b' := by rw [modulus, mul_mul_mul_comm, ← absDet_add, ← absDet_add, absDet_inv, mul_comm]; simp
  simp only [constant, mul_assoc, lower_mul_blockDiag, modulus_mul, blockDiag_mul_blockDiag₂]
  rw [integral_both L b'⁻¹ a' fun x => φ (bl a b * (bl a' b' * lower x)), this]; ring
theorem constant_left (h : Left L.ψ φ) {u₁ u₂} (h₁ : Uni u₁) (h₂ : Uni u₂) (a b) : constant L φ (u₁ * a) (u₂ * b) = L.ψ (sup 0 u₁ + sup 0 u₂) * constant L φ a b := by
  simp only [constant, blockDiag_mul_blockDiag₂, mul_assoc, h _ _ (unipotent_blockDiag h₁ h₂).1, (unipotent_blockDiag h₁ h₂).2, integral_const_mul, modulus_mul, modulus_unit (degree_uni h₁) (degree_uni h₂)]; ring
theorem constant_overBall (h : φ ∈ compacts L _) (r a b) : constant L (overBall L r φ) a b = vol L m₁ m₂ r * constant L φ a b := by
  have := Cell.haar L m₂ m₁
  rw [constant, integral_overBall h _ (fun _ i => integrable i a b) fun y _ F => integral_add_left_eq_self F y, mul_left_comm, constant]
theorem exists_mean (h : φ ∈ compacts L _) : ∃ r > 0, ∃ C₁ C₂ R, IsCompact C₁ ∧ IsCompact C₂ ∧
    ∀ a b x, overBall L r φ (bl a b * lower x) ≠ 0 → (∃ w, Uni w ∧ w * a ∈ C₁) ∧ (∃ w, Uni w ∧ w * b ∈ C₂) ∧ ‖x‖ ≤ R := by
  obtain ⟨r, r0, z⟩ := ((eventually_gt_atTop 0).and (s_baire L _ _ φ h)).exists
  obtain ⟨C, c, d, e⟩ := exists_compact (overBall_mem h r)
  obtain ⟨C₁, C₂, R, c₁, c₂, i⟩ := bounds c fun g j k => d g j (z g k)
  exact ⟨r, r0, C₁, C₂, R, c₁, c₂, fun a b x j => have ⟨u, k, l⟩ := e _ j; i u a b x k l⟩
theorem constant_mem (h : φ ∈ compacts L _) : constant L φ ∈ tensors L m₁ m₂ := by
  obtain ⟨r, r0, C₁, C₂, R, c₁, c₂, i⟩ := exists_mean h
  obtain ⟨t, t0, j⟩ := h.1.2
  have s a b (k : constant L φ a b ≠ 0) : ∃ x, overBall L r φ (bl a b * lower x) ≠ 0 := by_contra fun l => mul_ne_zero (vol_ne r0) k (by
    rw [← constant_overBall h, constant, funext fun x => not_not.1 (not_exists.1 l x), integral_zero, mul_zero])
  have l {k₁ k₂} (h₁ : k₁ ∈ PrincipalCongruenceSubgroup₉ v m₁ t) (h₂ : k₂ ∈ PrincipalCongruenceSubgroup₉ v m₂ t) (a b) : constant L φ (a * k₁) (b * k₂) = constant L φ a b := by
    simpa [modulus_unit (degree_eq_zero_of_mem_maximalCompact h₁.1) (degree_eq_zero_of_mem_maximalCompact h₂.1), smoothOfLevel_iff.1 j _ (bl_mem_Kl h₁ h₂)] using (constant_right φ a b k₁ k₂).symm
  exact mem_tensors.2 ⟨t, t0, C₁, C₂, c₁, c₂,
    fun b => ⟨fun u a k => by simpa [sup_one] using constant_left h.1.1 k uni_one a b, smoothOfLevel_iff.2 fun k o a => by simpa using l o (congr v _ t).one_mem a b, fun a k => (s a b k).elim fun x o => (i a b x o).1⟩,
    fun a => ⟨fun u b k => by simpa [sup_one] using constant_left h.1.1 uni_one k a b, smoothOfLevel_iff.2 fun k o b => by simpa using l (congr v _ t).one_mem o a b, fun b k => (s a b k).elim fun x o => (i a b x o).2.1⟩⟩
theorem kernel (h : φ ∈ compacts L _) (z : constant L φ = 0) : ∀ᶠ r in atTop, overBall L r φ = 0 := by
  obtain ⟨r, r0, C₁, C₂, R, -, -, i⟩ := exists_mean h
  filter_upwards [s_baire L _ _ φ h, eventually_ge_atTop r, eventually_ge_atTop R] with r' j k l
  refine funext fun g => by_contra fun n => ?_
  obtain ⟨u, a, b, x, o, rfl⟩ := exists_cell (mt (j g) n)
  refine mul_ne_zero (vol_ne (L := L) (m₁ := m₁) (m₂ := m₂) r0) n ?_
  rw [(overBall_mem h _).1.1 _ _ o, mul_left_comm, ← overBall_overBall h k, mul_eq_zero_iff_left (psi_ne _)]
  by_cases hx : ‖x‖ ≤ r'
  · rw [overBall_lower hx, overBall, ← integral_eq_ball L fun y p => (i a b y p).2.2.trans l, ← mul_eq_zero_iff_left (modulus_ne_zero a b), ← constant, constant_overBall h, z]
    simp
  · exact setIntegral_eq_zero_of_forall_eq_zero fun y p => by_contra fun q => hx ((norm_add_le_iff p).1 ((i a b _ (by rwa [lower_add, ← mul_assoc])).2.2.trans l))
theorem onto {F} (h : F ∈ tensors L m₁ m₂) : ∃ φ ∈ compacts L (m₁ + m₂), constant L φ = F := by
  obtain ⟨φ, i, j⟩ := extend (Submodule.smul_mem _ (vol L m₁ m₂ 1)⁻¹ (tensors_absDet h (-(-m₂ / 2)) (-(m₁ / 2))))
  refine ⟨φ, i, funext₂ fun a b => ?_⟩
  rw [constant, integral_eq_ball L (r := 1) fun x k => by_contra fun l => k (by rw [j, ite_eq_right l]), setIntegral_congr_fun (isCompact_ball 1).measurableSet fun x k => (j a b x).trans (ite_eq_left k),
    setIntegral_const, real_smul, ← vol, modulus]
  simp only [Pi.smul_apply, smul_eq_mul, absDet_neg]
  field_simp [vol_ne, absDet_ne_zero]
end ConstantTermBounds
open ConstantTermBounds

theorem s_constant {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_constant L := fun _ _ =>
  ⟨(Set.image_subset_iff.2 fun _ => constant_mem).antisymm fun _ => onto, fun φ h => ⟨kernel h, fun a b => ⟨integrable h a b, constant_right φ a b⟩⟩⟩

end GeneralLinearForms.Deligne
