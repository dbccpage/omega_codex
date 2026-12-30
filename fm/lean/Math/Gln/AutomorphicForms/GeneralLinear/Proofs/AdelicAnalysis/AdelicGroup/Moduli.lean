import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem keyM (M : (Ad k)ˣ) (x : Ad k) (h : IsIntegralAdele₂ ((M⁻¹).val * x)) (v : Pl k) : ‖pv v x‖ ≤ ‖pv v M.val‖ := by
  have h1 := h v
  rw [map_mul, norm_mul] at h1
  have e : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, M.mul_inv, map_one, norm_one]
  calc ‖pv v x‖ = ‖pv v M.val‖ * (‖pv v (M⁻¹).val‖ * ‖pv v x‖) := by rw [← mul_assoc, e, one_mul]
    _ ≤ ‖pv v M.val‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := mul_one _

theorem keyI (x : Ad k) (a b : Fin n) (h : IsIntegralAdele₂ (x - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b)) (v : Pl k) : ‖pv v x‖ ≤ 1 := by
  have e : pv v x = pv v (x - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by
    rw [map_sub, localPart_one_matrix_apply, sub_add_cancel]
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h v) (one_le a b))

theorem localComponent_val_sub_one_apply (v : Pl k) (y : G k n) (a b : Fin n) :
    ((gv v y).val - 1) a b = pv v (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) := by
  rw [map_sub, localPart_one_matrix_apply]; rfl
theorem gv_inv_sub_one_apply (v : Pl k) (y : G k n) (a b : Fin n) :
    ((gv v y).inv - 1) a b = pv v (y.inv a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) := by
  rw [map_sub, localPart_one_matrix_apply]; rfl
theorem ginf_val_sub_one_apply (y : G k n) (a b : Fin n) :
    ((glInfiniteComponent y).val - 1) a b = pinf (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) := by
  rw [map_sub, infinitePart_one_matrix_apply]; rfl
theorem ginf_inv_sub_one_apply (y : G k n) (a b : Fin n) :
    ((glInfiniteComponent y).inv - 1) a b = pinf (y.inv a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) := by
  rw [map_sub, infinitePart_one_matrix_apply]; rfl

theorem norm_inv_sub_one_le_of_integral (B : AdeleComponentProperties k) (v : Pl k) (g : GL (Fin n) (v.adicCompletion k)) (hK : g ∈ KO v n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a b, ‖(g.val - 1) a b‖ ≤ r) (a b : Fin n) : ‖(g.inv - 1) a b‖ ≤ r := by
  have e : g.inv - 1 = -(g.inv * (g.val - 1)) := by rw [Matrix.mul_sub, g.inv_val, Matrix.mul_one]; abel
  rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun c _ =>
    (norm_mul_le_of_le ((mem_integralGL_iff_norm_entries_le_one₂ B v g).1 hK a c).2 (h c b)).trans (by rw [one_mul])

theorem setOf_near_univ_mem_nhds_one (B : AdeleComponentProperties k) (ε : ℝ) (M : (Ad k)ˣ) (hε : 0 < ε) : {y : G k n | Near Set.univ ε M y} ∈ 𝓝 1 := by
  let I : Set (Ad k) := {x | IsIntegralAdele₂ ((M⁻¹).val * x)} ∩ {x | IsIntegralAdele₂ x}
  have i0 : IsIntegralAdele₂ (0 : Ad k) := fun v => by simp
  have hI : I ∈ 𝓝 (0 : Ad k) := by
    refine Filter.inter_mem ?_ (B.opn.isOpen.mem_nhds i0)
    have e : {x : Ad k | IsIntegralAdele₂ ((M⁻¹).val * x)} = (fun x => (M⁻¹).val * x) ⁻¹' {x | IsIntegralAdele₂ x} := rfl
    rw [e]
    refine ((continuous_const_mul (M⁻¹).val).continuousAt (x := 0)).preimage_mem_nhds ?_
    rw [mul_zero]; exact B.opn.isOpen.mem_nhds i0
  have hv : ∀ a b, {y : G k n | y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ I} ∈ 𝓝 1 := fun a b => by
    have c : Continuous fun y : G k n => y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b :=
      (Units.continuous_val.matrix_elem a b).sub continuous_const
    refine c.continuousAt.preimage_mem_nhds ?_
    show I ∈ 𝓝 ((1 : G k n).val a b - _); rw [Units.val_one, sub_self]; exact hI
  have hi : ∀ a b, {y : G k n | y.inv a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ I} ∈ 𝓝 1 := fun a b => by
    have c : Continuous fun y : G k n => y.inv a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b :=
      (Units.continuous_coe_inv.matrix_elem a b).sub continuous_const
    refine c.continuousAt.preimage_mem_nhds ?_
    show I ∈ 𝓝 ((1 : G k n).inv a b - _)
    have e1 : (1 : G k n).inv = 1 := rfl
    rw [e1, sub_self]; exact hI
  have h0 : {y : G k n | ‖(glInfiniteComponent y).val - 1‖ ≤ ε} ∈ 𝓝 1 := by
    have c : Continuous fun y : G k n => ‖(glInfiniteComponent y).val - 1‖ :=
      continuous_norm.comp ((Units.continuous_val.comp (cont_map _ B.cont.1)).sub continuous_const)
    refine Filter.mem_of_superset ((c.isOpen_preimage _ isOpen_Iio).mem_nhds ?_) fun y (hy : _ < ε) => show _ ≤ ε from le_of_lt hy
    show ‖(glInfiniteComponent (1 : G k n)).val - 1‖ < ε
    rw [map_one, Units.val_one, sub_self, norm_zero]; exact hε
  have hall := Filter.iInter_mem.2 fun a => Filter.iInter_mem.2 fun b => Filter.inter_mem (hv a b) (hi a b)
  filter_upwards [h0, hall] with y hy0 hy
  simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy
  refine ⟨hy0, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨(mem_integralGL_iff_norm_entries_le_one₂ B v _).2 fun a b => ⟨?_, ?_⟩, fun a b => ?_⟩⟩
  · exact keyI _ a b (hy a b).1.2 v
  · exact keyI _ a b (hy a b).2.2 v
  · rw [localComponent_val_sub_one_apply]; exact keyM M _ (hy a b).1.1 v

theorem mkM (B : AdeleComponentProperties k) (S : Set (Pl k)) (m : ℕ) (hm : m ≠ 0) :
    ∃ M : (Ad k)ˣ, pinf M.val = 1 ∧ ∀ v, pv v M.val = if v ∈ S then (m : v.adicCompletion k) else 1 := by
  have hk : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨x, hx0, hxv⟩ := B.ex 1 (fun v => if v ∈ S then (m : v.adicCompletion k) else 1)
    (Eventually.of_forall fun v => by split_ifs; exacts [norm_natCast_le_one₃ v m, by simp])
  obtain ⟨y, hy0, hyv⟩ := B.ex 1 (fun v => if v ∈ S then algebraMap k (v.adicCompletion k) (m : k)⁻¹ else 1) (by
    filter_upwards [B.ae (algebraMap k (Ad k) (m : k)⁻¹)] with v hv
    rw [(B.alg _).2.1 v] at hv; split_ifs; exacts [hv, by simp])
  have hxy : x * y = 1 := B.ext _ _ (by rw [map_mul, hx0, hy0, map_one, mul_one]) fun v => by
    rw [map_mul, hxv, hyv, map_one]; split_ifs
    · rw [← map_natCast (algebraMap k (v.adicCompletion k)), ← map_mul, mul_inv_cancel₀ hk, map_one]
    · rw [mul_one]
  exact ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, hx0, hxv⟩

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
