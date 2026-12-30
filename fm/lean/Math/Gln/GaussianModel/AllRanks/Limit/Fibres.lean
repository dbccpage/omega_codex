import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries
import Gln.GaussianModel.AllRanks.Limit.DirichletProductFormula
import Gln.GaussianModel.AllRanks.Chain.Structure

namespace Grand.Limit

open NumberField IsDedekindDomain

variable {n : ℕ} [HasField n] {P : Type} (v : HeightOneSpectrum (𝓞 (Fld n))) (w : InfinitePlace (Fld n))

section

variable [FixedPlaces n P]

theorem fieldAnomaly_mem_units (a) : (fun p : P => (chain p).fieldAnomaly a) ∈ units P := G_mem_units _

theorem zFin_sub_zInf : (fun p : P => (chain p).zFin v - (chain p).zInf w) ∈ units P := by
  refine (Submodule.Quotient.eq _).1 (eq_of_numbers v (x := (units P).mkQ fun p => (chain p).zFin v)
    (y := fun w => (units P).mkQ fun p => (chain p).zInf w) (fun a z o => ?_) w)
  simp only [← map_smul, ← map_sum, ← map_add]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Set.mem_of_eq_of_mem (funext fun p => ?_) (neg_mem (fieldAnomaly_mem_units (P := P) (.mk0 a z))))
  rw [Pi.neg_apply, (isFixed p).fieldAnomaly_eq_sum, finsum_eq_single _ v fun v' e => by rw [Units.val_mk0, o v' e, Real.log_one, mul_zero]]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0, mul_comm ((chain p).zInf _)]; ring

theorem zFin_sub_z : (fun p : P => (chain p).zFin v - (fdeg n : ℝ)⁻¹ * z p) ∈ units P := by
  refine Set.mem_of_eq_of_mem (funext fun p => ?_) ((units P).smul_mem (fdeg n : ℝ)⁻¹
    ((units P).sum_mem (t := .univ) fun (w : InfinitePlace (Fld n)) _ => (units P).smul_mem (w.mult : ℝ) (zFin_sub_zInf v w)))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    mul_comm _ ((chain p).zInf _), Chain.sum_zInf]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (fieldDegree_pos n).ne')]

theorem zInf_sub_z : (fun p : P => (chain p).zInf w - (fdeg n : ℝ)⁻¹ * z p) ∈ units P :=
  let ⟨p⟩ := Divisors.nonempty P
  Set.mem_of_eq_of_mem (funext fun _ => by simp) (sub_mem (zFin_sub_z (P := P) (chain p).prime) (zFin_sub_zInf (chain p).prime w))

theorem zFin_or_zInf (c : Chain n) : c.zFin v = 0 ∨ c.zInf w = 0 := c.z_nonneg.lt_or_eq.imp (c.zFin_of_z_pos · v) (c.zInf_of_sharp ·.symm w)

theorem isConvex_zFin : IsConvex fun p : P => (chain p).zFin v :=
  let ⟨w⟩ : Nonempty (InfinitePlace (Fld n)) := inferInstance
  ((IsConvex.of_unit (zFin_sub_zInf v w)).max .zero).congr fun p => by
    rcases zFin_or_zInf v w (chain p) with h | h <;> simp [h, Chain.zFin_nonneg, Chain.zInf_nonneg]

theorem isConvex_zInf : IsConvex fun p : P => (chain p).zInf w :=
  let ⟨p⟩ := Divisors.nonempty P
  ((isConvex_zFin (chain p).prime).add (.of_unit (neg_mem (zFin_sub_zInf (chain p).prime w)))).congr fun _ => by simp

theorem isConvex_zFin' : IsConvex fun p : P => (chain p).fieldMirror.zFin v := by simpa using isSymmetry_mirror (isConvex_zFin (P := P) v)

theorem isConvex_zInf' : IsConvex fun p : P => (chain p).fieldMirror.zInf w := by simpa using isSymmetry_mirror (isConvex_zInf (P := P) w)

theorem tame_zFin : Tame fun p : P => (chain p).zFin v := (isConvex_zFin v).tame

theorem tame_zInf : Tame fun p : P => (chain p).zInf w := (isConvex_zInf w).tame

theorem tame_fieldAnomaly (a) : Tame fun p : P => (chain p).fieldAnomaly a := tame_G _

end

variable [Setting n P]

@[simp] theorem cls_fieldAnomaly (a) : cls (fun p : P => (chain p).fieldAnomaly a) = 0 := cls_G _

theorem cls_zFin : cls (fun p : P => (chain p).zFin v) = (fdeg n : ℂ)⁻¹ • cls (z : P → ℝ) := by
  rw [cls_eq_of_unit (zFin_sub_z v), cls_real_mul]; simp

theorem cls_zInf : cls (fun p : P => (chain p).zInf w) = (fdeg n : ℂ)⁻¹ • cls (z : P → ℝ) := by
  rw [cls_eq_of_unit (zInf_sub_z w), cls_real_mul]; simp

theorem cls_zFin' : cls (fun p : P => (chain p).fieldMirror.zFin v) = (fdeg n : ℂ)⁻¹ • cls (z' : P → ℝ) := by
  rw [← reflect_z, ← map_smul, ← cls_zFin v, reflect_cls]; simp

theorem cls_zInf' : cls (fun p : P => (chain p).fieldMirror.zInf w) = (fdeg n : ℂ)⁻¹ • cls (z' : P → ℝ) := by
  rw [← reflect_z, ← map_smul, ← cls_zInf w, reflect_cls]; simp

end Grand.Limit
