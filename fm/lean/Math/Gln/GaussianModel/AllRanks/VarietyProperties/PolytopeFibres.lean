import Gln.GaussianModel.AllRanks.Limit.DirichletProductFormula
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Places
import Gln.GaussianModel.AllRanks.Chain.Structure
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes

noncomputable section
namespace Grand.Export
open NumberField IsDedekindDomain Toric
variable {n : ℕ} [HasField n] (v : HeightOneSpectrum (𝓞 (Fld n))) (w : InfinitePlace (Fld n))

variable (n) in
private def units : Submodule ℝ ({c : Chain n // c.IsFixed} → ℝ) := (LinearMap.pi fun c : {c : Chain n // c.IsFixed} => c.1.G).range

private theorem exists_val {u} (h : u ∈ units n) : ∃ φ : Exponent n, ∀ c (f : Chain.IsFixed c), u ⟨c, f⟩ = c.val φ := by
  obtain ⟨φ, rfl⟩ := h
  obtain ⟨_, _, -, h⟩ := Limit.Build.exists_exponent (HasField.pos n).ne' 0
  exact (h φ).imp fun _ h c _ => h.2 c

private theorem zFin_sub_zInf : (fun p => p.1.zFin v - p.1.zInf w) ∈ units n := by
  refine (Submodule.Quotient.eq _).1 (Limit.eq_of_numbers v (x := (units n).mkQ fun p => p.1.zFin v)
    (y := fun w => (units n).mkQ fun p => p.1.zInf w) (fun a z o => ?_) w)
  simp only [← map_smul, ← map_sum, ← map_add]
  have m : (fun p => p.1.fieldAnomaly (.mk0 a z)) ∈ units n := ⟨_, rfl⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 (Set.mem_of_eq_of_mem (funext fun p => ?_) (neg_mem m))
  rw [Pi.neg_apply, p.2.fieldAnomaly_eq_sum, finsum_eq_single _ v fun v' e => by rw [Units.val_mk0, o v' e, Real.log_one, mul_zero]]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0, mul_comm (p.1.zInf _)]; ring

private theorem zFin_sub_z : (fun p => p.1.zFin v - (fdeg n : ℝ)⁻¹ * p.1.z) ∈ units n := by
  refine Set.mem_of_eq_of_mem (funext fun p => ?_) ((units n).smul_mem (fdeg n : ℝ)⁻¹
    ((units n).sum_mem (t := .univ) fun (w : InfinitePlace (Fld n)) _ => (units n).smul_mem (w.mult : ℝ) (zFin_sub_zInf v w)))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    mul_comm _ (p.1.zInf _), Chain.sum_zInf]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (fieldDegree_pos n).ne')]

theorem exists_fibre (s : Finset (HeightOneSpectrum (𝓞 (Fld n)))) {a : _ → ℝ} (pos : ∀ v ∈ s, 0 ≤ a v) : ∃ φ : Exponent n, ∀ c : Chain n, c.IsFixed →
    ∑ v ∈ s, a v * c.zFin v - (∑ v ∈ s, a v) * (c.z / fdeg n) = c.val φ ∧ ∑ v ∈ s, a v * c.zFin v = seg φ c.val := by
  refine (exists_val ((units n).sum_mem (t := s) fun v _ => (units n).smul_mem (a v) (zFin_sub_z v))).imp fun φ h c f => ?_
  have e : ∑ v ∈ s, a v * c.zFin v - (∑ v ∈ s, a v) * (c.z / fdeg n) = c.val φ := by
    simp [← h c f, mul_sub, Finset.sum_mul, div_eq_inv_mul]
  refine ⟨e, show _ = max (c.val φ) 0 from ?_⟩
  rw [← e]
  obtain p | z := c.z_nonneg.lt_or_eq
  · have := Finset.sum_nonneg pos
    simp only [c.zFin_of_z_pos p, mul_zero, Finset.sum_const_zero]
    exact (max_eq_right (sub_nonpos.2 (by positivity))).symm
  · simpa [← z] using Finset.sum_nonneg fun v m => mul_nonneg (pos v m) (c.zFin_nonneg v)

theorem exists_seg : ∃ φ : Exponent n, ∀ c : Chain n, c.IsFixed → seg φ c.val = c.zFin v ∧ seg (-φ) c.val = c.zInf w :=
  (exists_val (zFin_sub_zInf v w)).imp fun φ h c f => by
    change max (c.val φ) 0 = _ ∧ max (c.val (-φ)) 0 = _
    rw [map_neg, ← h c f]
    obtain e | e := c.z_nonneg.lt_or_eq.imp (c.zFin_of_z_pos · v) (c.zInf_of_sharp ·.symm w) <;> simp [e, Chain.zFin_nonneg, Chain.zInf_nonneg]

theorem polytope_zFin : ∃ Z, IsPolytope Z ∧ ∀ c : Chain n, c.IsFixed → Z c.val = c.zFin v :=
  let ⟨φ, h⟩ := exists_seg v (Classical.arbitrary _); ⟨_, isPolytope_seg φ, fun c f => (h c f).1⟩

theorem polytope_zInf : ∃ Z, IsPolytope Z ∧ ∀ c : Chain n, c.IsFixed → Z c.val = c.zInf w := by
  obtain _ | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (Chain n)
  · exact ⟨0, .zero, isEmptyElim⟩
  obtain ⟨φ, h⟩ := exists_seg c.prime w
  exact ⟨_, isPolytope_seg (-φ), fun c f => (h c f).2⟩

theorem polytope_z : ∃ Z, IsPolytope Z ∧ ∀ c : Chain n, Z c.val = c.z := by
  obtain ⟨_, _, -, h⟩ := Limit.Build.exists_exponent (HasField.pos n).ne' 0
  obtain ⟨φ, -, e⟩ := h (-(Real.log 2)⁻¹ • Chain.shrink 2 (Chain.origin n))
  refine ⟨_, isPolytope_seg φ, fun c => show max (c.val φ) 0 = _ from ?_⟩
  rw [← e, Chain.z, ← max_div_div_right (by positivity)]
  simp [Chain.anomaly, div_eq_inv_mul]
end Grand.Export
