import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.EulerPoincareFunction
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.PrescribedNormClasses
section
section
open scoped Classical
open Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
def c0 (x : GLv (Fin 2) v) : ℝ := max ‖x.val 0 0‖ ‖x.val 1 0‖
def c1 (x : GLv (Fin 2) v) : ℝ := max ‖x.val 0 1‖ ‖x.val 1 1‖
def mx (x : GLv (Fin 2) v) : ℝ := max (c0 x) (c1 x)
def VertexDistancePow (x : GLv (Fin 2) v) : ℝ := mx x ^ 2 / ‖x.val.det‖
theorem ent_le (x : GLv (Fin 2) v) (i j : Fin 2) : ‖x.val i j‖ ≤ mx x := by
  unfold mx c0 c1
  fin_cases i <;> fin_cases j <;> simp
theorem maxEntryNorm_le₂ {x : GLv (Fin 2) v} {r : ℝ} (h : ∀ i j, ‖x.val i j‖ ≤ r) : mx x ≤ r :=
  max_le (max_le (h 0 0) (h 1 0)) (max_le (h 0 1) (h 1 1))
theorem exists_norm_eq_maxEntryNorm (x : GLv (Fin 2) v) : ∃ i j, ‖x.val i j‖ = mx x := by
  unfold mx c0 c1
  rcases max_choice (max ‖x.val 0 0‖ ‖x.val 1 0‖) (max ‖x.val 0 1‖ ‖x.val 1 1‖) with h | h <;> rw [h]
  · rcases max_choice ‖x.val 0 0‖ ‖x.val 1 0‖ with h | h <;> rw [h]
    exacts [⟨0, 0, rfl⟩, ⟨1, 0, rfl⟩]
  · rcases max_choice ‖x.val 0 1‖ ‖x.val 1 1‖ with h | h <;> rw [h]
    exacts [⟨0, 1, rfl⟩, ⟨1, 1, rfl⟩]
theorem maxEntryNorm_pos (x : GLv (Fin 2) v) : 0 < mx x := by
  by_contra h
  have : ∀ i j, x.val i j = 0 := fun i j => norm_le_zero_iff.1 ((ent_le x i j).trans (not_lt.1 h))
  have := x.isUnit.map Matrix.detMonoidHom
  simp [Matrix.det_fin_two, *] at this
theorem det_ne (x : GLv (Fin 2) v) : x.val.det ≠ 0 := (x.isUnit.map Matrix.detMonoidHom).ne_zero
theorem maxEntryNorm_mul_integral_le {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : mx (x * k) ≤ mx x ∧ mx (k * x) ≤ mx x := by
  constructor
  · refine maxEntryNorm_le₂ fun i j => ?_
    rw [val_mul_fin_two_apply]
    refine norm_add_le_of_le_local ?_ ?_ <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (ent hk 0 j)).trans (ent_le x i 0)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (ent hk 1 j)).trans (ent_le x i 1)
  · refine maxEntryNorm_le₂ fun i j => ?_
    rw [val_mul_fin_two_apply]
    refine norm_add_le_of_le_local ?_ ?_ <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ent hk i 0)).trans (ent_le x 0 j)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ent hk i 1)).trans (ent_le x 1 j)
theorem maxEntryNorm_mul_integral {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : mx (x * k) = mx x ∧ mx (k * x) = mx x := by
  have a := maxEntryNorm_mul_integral_le (x := x * k) (inv_mem hk)
  have b := maxEntryNorm_mul_integral_le (x := k * x) (inv_mem hk)
  simp only [mul_inv_cancel_right, inv_mul_cancel_left] at a b
  exact ⟨le_antisymm (maxEntryNorm_mul_integral_le hk).1 a.1, le_antisymm (maxEntryNorm_mul_integral_le hk).2 b.2⟩
theorem norm_det_mul_integral {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) :
    ‖(x * k).val.det‖ = ‖x.val.det‖ ∧ ‖(k * x).val.det‖ = ‖x.val.det‖ := by
  simp [Units.val_mul, det_mul, (mem_K2.1 hk).2]
theorem Nx_mul_integral {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : VertexDistancePow (x * k) = VertexDistancePow x ∧ VertexDistancePow (k * x) = VertexDistancePow x := by
  unfold VertexDistancePow
  rw [(maxEntryNorm_mul_integral hk).1, (maxEntryNorm_mul_integral hk).2, (norm_det_mul_integral hk).1, (norm_det_mul_integral hk).2]
  exact ⟨rfl, rfl⟩
theorem sc_val (u : (Fv F v)ˣ) (x : GLv (Fin 2) v) (i j : Fin 2) : (scG v u * x).val i j = u * x.val i j := by
  rw [val_mul_fin_two_apply]
  fin_cases i <;> fin_cases j <;> simp [scG]
theorem sc_comm (u : (Fv F v)ˣ) (x : GLv (Fin 2) v) : scG v u * x = x * scG v u :=
  ext2 (by simp [val_mul_fin_two_apply, scG, mul_comm]) (by simp [val_mul_fin_two_apply, scG, mul_comm]) (by simp [val_mul_fin_two_apply, scG, mul_comm])
    (by simp [val_mul_fin_two_apply, scG, mul_comm])
theorem Nx_scG_mul (u : (Fv F v)ˣ) (x : GLv (Fin 2) v) : VertexDistancePow (scG v u * x) = VertexDistancePow x := by
  have m : mx (scG v u * x) = ‖u.val‖ * mx x := by
    simp only [mx, c0, c1, sc_val, norm_mul]
    rw [← mul_max_of_nonneg _ _ (norm_nonneg _), ← mul_max_of_nonneg _ _ (norm_nonneg _),
      ← mul_max_of_nonneg _ _ (norm_nonneg _)]
  have d : ‖(scG v u * x).val.det‖ = ‖u.val‖ ^ 2 * ‖x.val.det‖ := by
    rw [val_det_fin_two, val_det_fin_two]
    simp only [sc_val]
    rw [show u.val * x.val 0 0 * (u.val * x.val 1 1) - u.val * x.val 0 1 * (u.val * x.val 1 0) =
      u.val ^ 2 * (x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0) by ring, norm_mul, norm_pow]
  have u0 : ‖u.val‖ ≠ 0 := by simp
  unfold VertexDistancePow
  rw [m, d]
  field_simp
theorem one_le_Nx (x : GLv (Fin 2) v) : 1 ≤ VertexDistancePow x := by
  unfold VertexDistancePow
  rw [one_le_div (norm_pos_iff.2 (det_ne x)), val_det_fin_two, sq]
  refine (norm_sub_le_of_le_local (r := mx x * mx x) ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_mul (ent_le _ _ _) (ent_le _ _ _) (norm_nonneg _) (maxEntryNorm_pos x).le
theorem exists_Nx_eq_qv_pow (x : GLv (Fin 2) v) : ∃ k : ℕ, VertexDistancePow x = qv v ^ k := by
  obtain ⟨i, j, e⟩ := exists_norm_eq_maxEntryNorm x
  have ne : x.val i j ≠ 0 := fun h => by simp [h] at e; exact (maxEntryNorm_pos x).ne' e.symm
  obtain ⟨a, ha⟩ := exists_norm_zpow ne
  obtain ⟨b, hb⟩ := exists_norm_zpow (det_ne x)
  have e1 : VertexDistancePow x = qv v ^ (2 * a - b) := by
    unfold VertexDistancePow
    rw [← e, ha, hb, zpow_sub₀ (residueCard_ne_zero₄ v), ← zpow_natCast, ← _root_.zpow_mul, mul_comm]
    norm_num
  have : 0 ≤ 2 * a - b := by
    by_contra c
    have := one_le_Nx x
    rw [e1] at this
    have := (one_le_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 this
    omega
  refine ⟨(2 * a - b).toNat, ?_⟩
  rw [e1, ← zpow_natCast, Int.toNat_of_nonneg this]
def wE (v : Pl F) : GLv (Fin 2) v := mk2 0 1 (unif v).val 0 (by simp)
theorem xw (x : GLv (Fin 2) v) (i : Fin 2) : (x * wE v).val i 0 = (unif v).val * x.val i 1 ∧
    (x * wE v).val i 1 = x.val i 0 := by
  simp [val_mul_fin_two_apply, wE, mul_comm]
theorem nle {a b : Fv F v} (h : ‖a‖ < ‖b‖) : ‖a‖ ≤ (qv v)⁻¹ * ‖b‖ := by
  have b0 : b ≠ 0 := norm_pos_iff.1 ((norm_nonneg a).trans_lt h)
  have := (norm_lt_one_iff (a / b)).1 (by rw [norm_div, div_lt_one (norm_pos_iff.2 b0)]; exact h)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 b0)] at this
  exact this
theorem c_disc {x : GLv (Fin 2) v} (h : c0 x < c1 x) : c0 x ≤ (qv v)⁻¹ * c1 x := by
  unfold c0 c1 at *
  rcases max_choice ‖x.val 0 0‖ ‖x.val 1 0‖ with a | a <;> rcases max_choice ‖x.val 0 1‖ ‖x.val 1 1‖ with b | b <;>
    rw [a, b] at h ⊢ <;> exact nle h
theorem vertexDistancePow_mul_normalizerElem (x : GLv (Fin 2) v) : (c0 x < c1 x → VertexDistancePow (x * wE v) = VertexDistancePow x / qv v) ∧
    (c1 x ≤ c0 x → VertexDistancePow (x * wE v) = qv v * VertexDistancePow x) := by
  have q1 := one_lt_residueCard₇ v
  have q0 : (0 : ℝ) < qv v := by linarith
  have e0 : c0 (x * wE v) = (qv v)⁻¹ * c1 x := by
    simp only [c0, c1, (xw x _).1, norm_mul, norm_unif]
    rw [mul_max_of_nonneg _ _ (by positivity)]
  have e1 : c1 (x * wE v) = c0 x := by simp only [c0, c1, (xw x _).2]
  have ed : ‖(x * wE v).val.det‖ = (qv v)⁻¹ * ‖x.val.det‖ := by
    simp [Units.val_mul, det_mul, wE, det_fin_two_of, norm_unif, mul_comm]
  have dpos := norm_pos_iff.2 (det_ne x)
  unfold VertexDistancePow mx
  rw [e0, e1, ed]
  constructor
  · intro h
    rw [max_eq_left (c_disc h), max_eq_right h.le]
    field_simp
  · intro h
    rw [max_eq_right ((mul_le_of_le_one_left (by unfold c1; positivity) (inv_le_one_of_one_le₀ q1.le)).trans h),
      max_eq_left h]
    field_simp
theorem wE_mul_self : wE v * wE v = scG v (unif v) := ext2 (by simp [val_mul_fin_two_apply, wE, scG]) (by simp [val_mul_fin_two_apply, wE, scG])
  (by simp [val_mul_fin_two_apply, wE, scG]) (by simp [val_mul_fin_two_apply, wE, scG])
def dl (x : GLv (Fin 2) v) : ℕ := (exists_Nx_eq_qv_pow x).choose
theorem vertexDistancePow_eq_pow (x : GLv (Fin 2) v) : VertexDistancePow x = qv v ^ dl x := (exists_Nx_eq_qv_pow x).choose_spec
theorem vertexDistance_lt_iff {x y : GLv (Fin 2) v} : dl x < dl y ↔ VertexDistancePow x < VertexDistancePow y := by
  rw [vertexDistancePow_eq_pow, vertexDistancePow_eq_pow, pow_lt_pow_iff_right₀ (one_lt_residueCard₇ v)]
theorem vertexDistance_eq_of_pow_eq {x y : GLv (Fin 2) v} (h : VertexDistancePow x = VertexDistancePow y) : dl x = dl y := by
  exact le_antisymm (not_lt.1 fun c => (vertexDistance_lt_iff.1 c).ne h.symm) (not_lt.1 fun c => (vertexDistance_lt_iff.1 c).ne h)
theorem vertexDistance_mul_integral {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : dl (x * k) = dl x ∧ dl (k * x) = dl x :=
  ⟨vertexDistance_eq_of_pow_eq (Nx_mul_integral hk).1, vertexDistance_eq_of_pow_eq (Nx_mul_integral hk).2⟩
theorem dl_scG_mul (u : (Fv F v)ˣ) (x : GLv (Fin 2) v) : dl (scG v u * x) = dl x := vertexDistance_eq_of_pow_eq (Nx_scG_mul u x)
theorem dl_mul_wE_mul_wE (x : GLv (Fin 2) v) : dl (x * wE v * wE v) = dl x := by
  rw [mul_assoc, wE_mul_self, ← sc_comm, dl_scG_mul]
theorem dl_mul_wE_lt_iff (x : GLv (Fin 2) v) : dl (x * wE v) < dl x ↔ c0 x < c1 x := by
  have q1 := one_lt_residueCard₇ v
  have n1 := (zero_lt_one.trans_le (one_le_Nx x))
  rw [vertexDistance_lt_iff]
  rcases lt_or_ge (c0 x) (c1 x) with h | h
  · rw [(vertexDistancePow_mul_normalizerElem x).1 h]
    exact ⟨fun _ => h, fun _ => div_lt_self n1 q1⟩
  · rw [(vertexDistancePow_mul_normalizerElem x).2 h]
    exact ⟨fun c => absurd c (not_lt.2 (le_mul_of_one_le_left n1.le q1.le)), fun c => absurd c (not_lt.2 h)⟩
theorem vertexDistance_mul_atkinLehner_ne (x : GLv (Fin 2) v) : dl (x * wE v) ≠ dl x := by
  intro e
  have q1 := one_lt_residueCard₇ v
  have n1 := (zero_lt_one.trans_le (one_le_Nx x))
  have e' : VertexDistancePow (x * wE v) = VertexDistancePow x := by rw [vertexDistancePow_eq_pow, vertexDistancePow_eq_pow, e]
  rcases lt_or_ge (c0 x) (c1 x) with h | h
  · rw [(vertexDistancePow_mul_normalizerElem x).1 h] at e'
    exact (div_lt_self n1 q1).ne e'
  · rw [(vertexDistancePow_mul_normalizerElem x).2 h] at e'
    exact (lt_mul_of_one_lt_left n1 q1).ne' e'
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem det_lt {x : GLv (Fin 2) v} (h : dl x ≠ 0) : ‖x.val.det‖ < mx x ^ 2 := by
  have q1 := one_lt_residueCard₇ v
  have : 1 < VertexDistancePow x := by rw [vertexDistancePow_eq_pow]; exact one_lt_pow₀ q1 h
  unfold VertexDistancePow at this
  rwa [one_lt_div (norm_pos_iff.2 (det_ne x))] at this
theorem num {x : GLv (Fin 2) v} (hd : ‖x.val.det‖ < mx x ^ 2) (i l : Fin 2) :
    ‖x.val l 1 * x.val i 0 - x.val l 0 * x.val i 1‖ < mx x ^ 2 := by
  have := maxEntryNorm_pos x
  rw [val_det_fin_two] at hd
  fin_cases i <;> fin_cases l
  · simp only [Fin.zero_eta, Fin.isValue]; rw [show x.val 0 1 * x.val 0 0 - x.val 0 0 * x.val 0 1 = 0 by ring]; simp; positivity
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [show x.val 1 1 * x.val 0 0 - x.val 1 0 * x.val 0 1 = x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0 by ring]; exact hd
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [show x.val 0 1 * x.val 1 0 - x.val 0 0 * x.val 1 1 = -(x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0) by ring,
      norm_neg]; exact hd
  · simp only [Fin.isValue, Fin.mk_one]; rw [show x.val 1 1 * x.val 1 0 - x.val 1 0 * x.val 1 1 = 0 by ring]; simp; positivity
theorem c_lt {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (h : ∀ l, ‖(x * k).val l 0‖ < mx x) : c0 (x * k) < c1 (x * k) := by
  have m := (maxEntryNorm_mul_integral (x := x) hk).1
  have a : c0 (x * k) < mx x := max_lt (h 0) (h 1)
  by_contra c
  have : mx (x * k) = c0 (x * k) := max_eq_left (not_lt.1 c)
  linarith
theorem aux_existence_result {x : GLv (Fin 2) v} (h : dl x ≠ 0) : ∃ k ∈ IntegralGLSubgroup v (Fin 2), c0 (x * k) < c1 (x * k) := by
  have hd := det_lt h
  have mp := maxEntryNorm_pos x
  obtain ⟨i, j, e⟩ := exists_norm_eq_maxEntryNorm x
  fin_cases j
  · have p0 : x.val i 0 ≠ 0 := fun c => by simp [c] at e; linarith
    have pn : 0 < ‖x.val i 0‖ := norm_pos_iff.2 p0
    simp only [Fin.zero_eta] at e
    have a0 : ‖-(x.val i 1) / x.val i 0‖ ≤ 1 := by rw [norm_div, norm_neg, div_le_one pn, e]; exact ent_le x _ _
    have hk : mk2 (-(x.val i 1) / x.val i 0) 1 1 0 (by simp) ∈ IntegralGLSubgroup v (Fin 2) :=
      mem_K2.2 ⟨⟨by simpa using a0, by simp, by simp, by simp⟩, by simp [det_fin_two_of]⟩
    refine ⟨_, hk, c_lt hk fun l => ?_⟩
    have ee : (x * mk2 (-(x.val i 1) / x.val i 0) 1 1 0 (by simp)).val l 0 =
        (x.val l 1 * x.val i 0 - x.val l 0 * x.val i 1) / x.val i 0 := by
      rw [val_mul_fin_two_apply]; simp; field_simp; ring
    rw [ee, norm_div, div_lt_iff₀ pn, e, ← sq]
    exact num hd i l
  · have p0 : x.val i 1 ≠ 0 := fun c => by simp [c] at e; linarith
    have pn : 0 < ‖x.val i 1‖ := norm_pos_iff.2 p0
    simp only [Fin.mk_one] at e
    have hk := kr_mem_integralGL2 (v := v) (r := -(x.val i 0) / x.val i 1) (by rw [norm_div, norm_neg, div_le_one pn, e]; exact ent_le x _ _)
    refine ⟨_, hk, c_lt hk fun l => ?_⟩
    have ee : (x * kr (-(x.val i 0) / x.val i 1)).val l 0 =
        -(x.val l 1 * x.val i 0 - x.val l 0 * x.val i 1) / x.val i 1 := by
      rw [val_mul_fin_two_apply]; simp [kr]; field_simp; ring
    rw [ee, norm_div, norm_neg, div_lt_iff₀ pn, e, ← sq]
    exact num hd i l
theorem sl {a b A B : Fv F v} {m : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hA : ‖A‖ < m) (hB : ‖B‖ < m) :
    ‖a * A - b * B‖ < m := by
  rw [sub_eq_add_neg]
  refine norm_add_lt_of_lt_local ?_ ?_
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hA
  · rw [norm_neg, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hb) hB
theorem col_lt {x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (h : c0 (x * k) < c1 (x * k)) (l : Fin 2) :
    ‖x.val l 0 * k.val 0 0 + x.val l 1 * k.val 1 0‖ < mx x := by
  rw [← val_mul_fin_two_apply, ← (maxEntryNorm_mul_integral (x := x) hk).1]
  have : ‖(x * k).val l 0‖ ≤ c0 (x * k) := by fin_cases l <;> simp [c0]
  exact this.trans_lt (h.trans_le (le_max_right _ _))
theorem unique_coset_of_lt {x k k' : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (hk' : k' ∈ IntegralGLSubgroup v (Fin 2))
    (h : c0 (x * k) < c1 (x * k)) (h' : c0 (x * k') < c1 (x * k')) : k⁻¹ * k' ∈ IwahoriGL2 v := by
  have A := col_lt hk h
  have B := col_lt hk' h'
  set D := k.val 0 0 * k'.val 1 0 - k.val 1 0 * k'.val 0 0
  obtain ⟨i, j, e⟩ := exists_norm_eq_maxEntryNorm x
  have mp := maxEntryNorm_pos x
  have key : ‖x.val i j * D‖ < mx x := by
    fin_cases j
    · show ‖x.val i 0 * D‖ < mx x
      rw [show x.val i 0 * D = k'.val 1 0 * (x.val i 0 * k.val 0 0 + x.val i 1 * k.val 1 0) -
        k.val 1 0 * (x.val i 0 * k'.val 0 0 + x.val i 1 * k'.val 1 0) by simp only [D]; ring]
      exact sl (ent hk' 1 0) (ent hk 1 0) (A i) (B i)
    · show ‖x.val i 1 * D‖ < mx x
      rw [show x.val i 1 * D = k.val 0 0 * (x.val i 0 * k'.val 0 0 + x.val i 1 * k'.val 1 0) -
        k'.val 0 0 * (x.val i 0 * k.val 0 0 + x.val i 1 * k.val 1 0) by simp only [D]; ring]
      exact sl (ent hk 0 0) (ent hk' 0 0) (B i) (A i)
  rw [norm_mul, e] at key
  have hD : ‖D‖ < 1 := by nlinarith [norm_nonneg D]
  refine mem_iwahoriGL2.2 ⟨mul_mem (inv_mem hk) hk', ?_⟩
  have ee : (k⁻¹ * k').val 1 0 = (k.val.det)⁻¹ * D := by
    rw [val_mul_fin_two_apply, inv_val]; simp only [D, Matrix.smul_apply, smul_eq_mul]; simp; ring
  rw [ee, norm_mul, norm_inv, (mem_K2.1 hk).2, inv_one, one_mul]
  exact hD
theorem norm_det_scalarGL_mul (c : (Fv F v)ˣ) (x : GLv (Fin 2) v) : ‖(scG v c * x).val.det‖ = ‖c.val‖ ^ 2 * ‖x.val.det‖ := by
  rw [val_det_fin_two, val_det_fin_two]
  simp only [sc_val]
  rw [show c.val * x.val 0 0 * (c.val * x.val 1 1) - c.val * x.val 0 1 * (c.val * x.val 1 0) =
    c.val ^ 2 * (x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0) by ring, norm_mul, norm_pow]
theorem exists_eq_scG_mul_of_dl_eq_zero {x : GLv (Fin 2) v} (h : dl x = 0) : ∃ n : ℤ, ∃ k ∈ IntegralGLSubgroup v (Fin 2), x = scG v (unif v ^ n) * k := by
  have N1 : VertexDistancePow x = 1 := by rw [vertexDistancePow_eq_pow, h, pow_zero]
  have dpos := norm_pos_iff.2 (det_ne x)
  have mp := maxEntryNorm_pos x
  have md : mx x ^ 2 = ‖x.val.det‖ := by unfold VertexDistancePow at N1; field_simp at N1; linarith
  obtain ⟨i, j, e⟩ := exists_norm_eq_maxEntryNorm x
  obtain ⟨a, ha⟩ := exists_norm_zpow (norm_pos_iff.1 (e ▸ mp))
  refine ⟨-a, (scG v (unif v ^ (-a)))⁻¹ * x, ?_, by group⟩
  have nc : ‖((unif v ^ (-a))⁻¹).val‖ = (mx x)⁻¹ := by
    rw [← e, ha, ← _root_.zpow_neg_one, ← _root_.zpow_mul, norm_unif_zpow, ← _root_.zpow_neg]; ring_nf
  rw [← map_inv]
  refine mem_K2.2 ⟨?_, ?_⟩
  · simp only [sc_val, norm_mul, nc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [inv_mul_le_iff₀ mp, mul_one] <;> exact ent_le x _ _
  · rw [norm_det_scalarGL_mul, nc, ← md]
    field_simp
theorem vertexDistance_one : dl (1 : GLv (Fin 2) v) = 0 := by
  have : VertexDistancePow (1 : GLv (Fin 2) v) = 1 := by simp [VertexDistancePow, mx, c0, c1]
  rw [vertexDistancePow_eq_pow] at this
  by_contra c
  have := one_lt_pow₀ (one_lt_residueCard₇ v) c
  linarith
end HilbertGaloisRepresentation
end
end
end
section
section
open scoped Classical
open Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem atkinLehner_inv : (wE v)⁻¹ = mk2 0 ((unif v).val)⁻¹ 1 0 (by simp) :=
  inv_eq_of_mul_eq_one_right (ext2 (by simp [val_mul_fin_two_apply, wE]) (by simp [val_mul_fin_two_apply, wE]) (by simp [val_mul_fin_two_apply, wE]) (by simp [val_mul_fin_two_apply, wE]))
theorem conj_normalizerElem_mem_iwahori {i : GLv (Fin 2) v} (hi : i ∈ IwahoriGL2 v) : (wE v)⁻¹ * i * wE v ∈ IwahoriGL2 v ∧ wE v * i * (wE v)⁻¹ ∈ IwahoriGL2 v := by
  obtain ⟨hk, h10⟩ := mem_iwahoriGL2.1 hi
  have u0 : (unif v).val ≠ 0 := by simp
  have nu := norm_unif (v := v)
  have q1 := one_lt_residueCard₇ v
  have c1 : ‖i.val 1 0 / (unif v).val‖ ≤ 1 := by
    rw [norm_div, nu, div_le_one (by positivity), ← norm_lt_one_iff]; exact h10
  have c2 : ‖(unif v).val * i.val 0 1‖ < 1 := by
    rw [norm_mul, nu]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (ent hk 0 1)) (inv_lt_one_of_one_lt₀ q1)
  have dt : ∀ x : GLv (Fin 2) v, ‖(x * i * x⁻¹).val.det‖ = 1 ∧ ‖(x⁻¹ * i * x).val.det‖ = 1 := fun x => by
    have := norm_ne_zero_iff.2 (det_ne x)
    constructor <;> simp [Units.val_mul, det_mul, (mem_K2.1 hk).2] <;> field_simp
  have e1 : ∀ a b, ((wE v)⁻¹ * i * wE v).val a b =
      !![i.val 1 1, i.val 1 0 / (unif v).val; (unif v).val * i.val 0 1, i.val 0 0] a b := fun a b => by
    rw [atkinLehner_inv]
    simp only [val_mul_fin_two_apply, wE, mkFinTwo_val]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp
  have e2 : ∀ a b, (wE v * i * (wE v)⁻¹).val a b =
      !![i.val 1 1, i.val 1 0 / (unif v).val; (unif v).val * i.val 0 1, i.val 0 0] a b := fun a b => by
    rw [atkinLehner_inv]
    simp only [val_mul_fin_two_apply, wE, mkFinTwo_val]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp
  constructor
  · refine mem_iwahoriGL2.2 ⟨mem_K2.2 ⟨?_, (dt _).2⟩, ?_⟩
    · simp only [e1, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      exact ⟨ent hk 1 1, c1, c2.le, ent hk 0 0⟩
    · simp only [e1, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      exact c2
  · refine mem_iwahoriGL2.2 ⟨mem_K2.2 ⟨?_, (dt _).1⟩, ?_⟩
    · simp only [e2, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      exact ⟨ent hk 1 1, c1, c2.le, ent hk 0 0⟩
    · simp only [e2, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      exact c2
theorem exists_eq_scalarGL_zpow_of_mem_zpowers {u : (Fv F v)ˣ} {t : GLv (Fin 2) v} (h : t ∈ Subgroup.zpowers (scG v u)) : ∃ n : ℤ, t = scG v (u ^ n) := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  exact ⟨n, (map_zpow _ _ _).symm⟩
theorem sc_KL {c : (Fv F v)ˣ} : scG v c ∈ IntegralGLSubgroup v (Fin 2) ↔ ‖c.val‖ = 1 := by
  have e : ∀ i j, (scG v c).val i j = c.val * (1 : Matrix (Fin 2) (Fin 2) (Fv F v)) i j := fun i j => by
    simpa using sc_val c 1 i j
  rw [mem_K2, val_det_fin_two]
  simp only [e, one_apply_eq, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, norm_mul,
    mul_one, norm_zero]
  constructor
  · rintro ⟨-, h⟩
    rw [zero_mul, sub_zero, norm_mul] at h
    nlinarith [norm_nonneg c.val]
  · intro h
    simp [h]
theorem trG {u : (Fv F v)ˣ} (hu : ‖u.val‖ < 1) {g y : GLv (Fin 2) v} (hy : y⁻¹ * g * y ∈ IntegralGLSubgroup v (Fin 2)) :
    Tr (IntegralGLSubgroup v (Fin 2)) (IwahoriGL2 v) (Subgroup.zpowers (scG v u)) (wE v) g (fun x => dl (y⁻¹ * x)) where
  hI := iwahoriGL2_le_integralGL
  cen t ht x := by obtain ⟨n, rfl⟩ := exists_eq_scalarGL_zpow_of_mem_zpowers ht; exact sc_comm _ _
  free t ht h := by
    obtain ⟨n, rfl⟩ := exists_eq_scalarGL_zpow_of_mem_zpowers ht
    have h1 := sc_KL.1 h
    rw [Units.val_zpow_eq_zpow_val, norm_zpow] at h1
    have u0 : 0 < ‖u.val‖ := by simp
    have : n = 0 := by
      by_contra c
      rcases lt_or_gt_of_ne c with c | c
      · have := one_lt_zpow_of_neg₀ u0 hu c; linarith
      · have := zpow_lt_one₀ u0 hu c; linarith
    simp [this]
  w1 i hi := (conj_normalizerElem_mem_iwahori hi).1
  w2 i hi := (conj_normalizerElem_mem_iwahori hi).2
  dK x k hk := by rw [← mul_assoc, (vertexDistance_mul_integral hk).1]
  dT t ht x := by
    obtain ⟨n, rfl⟩ := exists_eq_scalarGL_zpow_of_mem_zpowers ht
    rw [← mul_assoc, ← sc_comm, mul_assoc, dl_scG_mul]
  dg x := by
    rw [show y⁻¹ * (g * x) = (y⁻¹ * g * y) * (y⁻¹ * x) by group, (vertexDistance_mul_integral hy).2]
  dw2 x := by rw [← mul_assoc, ← mul_assoc, dl_mul_wE_mul_wE]
  valueMulNe x := by rw [← mul_assoc]; exact vertexDistance_mul_atkinLehner_ne _
  aux_existence_result x h := by
    obtain ⟨k, hk, c⟩ := aux_existence_result h
    refine ⟨k, hk, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← (vertexDistance_mul_integral (x := y⁻¹ * x) hk).1]
    exact (dl_mul_wE_lt_iff _).2 c
  unique_coset_of_lt x k hk k' hk' a b := by
    rw [← mul_assoc, ← mul_assoc, ← (vertexDistance_mul_integral (x := y⁻¹ * x) hk).1, dl_mul_wE_lt_iff] at a
    rw [← mul_assoc, ← mul_assoc, ← (vertexDistance_mul_integral (x := y⁻¹ * x) hk').1, dl_mul_wE_lt_iff] at b
    exact unique_coset_of_lt hk hk' a b
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {u ε : (Fv F v)ˣ} {h : ℕ}
theorem scalar_uniformizer_zpow_decomposition (hh : 0 < h) (hε : ‖ε.val‖ = 1) (hu : u = unif v ^ (h : ℤ) * ε) (n : ℤ) :
    ∃ i : Fin h, ∃ m : ℤ, ∃ k ∈ IntegralGLSubgroup v (Fin 2), scG v (unif v ^ n) = scG v (u ^ m) * scG v (unif v ^ (i : ℤ)) * k := by
  have hz : (0 : ℤ) < h := by exact_mod_cast hh
  have l1 := Int.emod_lt_of_pos n hz
  have l0 := Int.emod_nonneg n hz.ne'
  refine ⟨⟨(n % h).toNat, by omega⟩, n / h, scG v (ε ^ (-(n / h))), sc_KL.2 (by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hε, _root_.one_zpow]), ?_⟩
  rw [← map_mul, ← map_mul]
  congr 1
  have e : n = h * (n / h) + (n % h).toNat := by
    rw [Int.toNat_of_nonneg l0]; have := Int.emod_def n h; linarith
  simp only
  rw [hu, mul_zpow, _root_.zpow_neg, mul_right_comm _ (ε ^ (n / h)), mul_inv_cancel_right, ← _root_.zpow_mul, ← zpow_add, ← e]
theorem conj_mul_scalar (c : (Fv F v)ˣ) (x z : GLv (Fin 2) v) : (x * scG v c)⁻¹ * z * (x * scG v c) = x⁻¹ * z * x := by
  have := sc_comm c (x⁻¹ * z * x)
  calc _ = (scG v c)⁻¹ * (scG v c * (x⁻¹ * z * x)) := by rw [this]; group
    _ = _ := by group
def StandardVertexOrbits (v : Pl F) (u : (Fv F v)ˣ) (h : ℕ) (y : GLv (Fin 2) v) :
    Finset (orbitRel.Quotient (Subgroup.zpowers (scG v u)) (GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2))) :=
  Finset.univ.image fun i : Fin h => qq _ (IntegralGLSubgroup v (Fin 2)) (y * scG v (unif v ^ (i : ℤ)))
theorem mem_standardVertexOrbits (hh : 0 < h) (hε : ‖ε.val‖ = 1) (hu : u = unif v ^ (h : ℤ) * ε) {g y : GLv (Fin 2) v}
    (hy : y⁻¹ * g * y ∈ IntegralGLSubgroup v (Fin 2)) (β) :
    β ∈ StandardVertexOrbits v u h y ↔ β ∈ FX (Subgroup.zpowers (scG v u)) (IntegralGLSubgroup v (Fin 2)) g ∧ dl (y⁻¹ * β.out.out) = 0 := by
  have hu1 : ‖u.val‖ < 1 := by
    rw [hu, Units.val_mul, norm_mul, hε, mul_one, norm_unif_zpow]
    exact zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by simp; omega)
  have T := trG hu1 hy
  constructor
  · intro hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨(qq_mem_FX_iff_conj_mem T.cen _).2 (by rw [conj_mul_scalar]; exact hy), ?_⟩
    have := T.apply_qq_out_out (y * scG v (unif v ^ (i : ℤ)))
    rw [this, ← mul_assoc, inv_mul_cancel, one_mul, ← mul_one (scG v _), dl_scG_mul, vertexDistance_one]
  · rintro ⟨-, hd⟩
    obtain ⟨n, k, hk, e⟩ := exists_eq_scG_mul_of_dl_eq_zero hd
    obtain ⟨i, m, k', hk', e'⟩ := scalar_uniformizer_zpow_decomposition hh hε hu n
    refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
    have hx : β.out.out = scG v (u ^ m) * (y * scG v (unif v ^ (i : ℤ))) * (k' * k) := by
      calc β.out.out = y * (y⁻¹ * β.out.out) := by group
        _ = y * scG v (u ^ m) * scG v (unif v ^ (i : ℤ)) * k' * k := by rw [e, e']; group
        _ = _ := by rw [← sc_comm (u ^ m) y]; group
    have ht : scG v (u ^ m) ∈ Subgroup.zpowers (scG v u) := Subgroup.mem_zpowers_iff.2 ⟨m, (map_zpow _ _ _).symm⟩
    exact (doubleCoset_eq_iff.2 ⟨_, ht, _, mul_mem hk' hk, hx⟩).symm.trans (qq_out_out β)
theorem norm_u (hε : ‖ε.val‖ = 1) (hu : u = unif v ^ (h : ℤ) * ε) : ‖u.val‖ = qv v ^ (-(h : ℤ)) := by
  rw [hu, Units.val_mul, norm_mul, hε, mul_one, norm_unif_zpow]
theorem card_standardVertexOrbits (hε : ‖ε.val‖ = 1) (hu : u = unif v ^ (h : ℤ) * ε) (y : GLv (Fin 2) v) :
    (StandardVertexOrbits v u h y).card = h := by
  rw [StandardVertexOrbits, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i j e
  obtain ⟨t, ht, k, hk, e⟩ := doubleCoset_eq_iff.1 e
  obtain ⟨m, rfl⟩ := exists_eq_scalarGL_zpow_of_mem_zpowers ht
  have ek : k = scG v ((unif v ^ (j : ℤ))⁻¹ * (u ^ m)⁻¹ * unif v ^ (i : ℤ)) := by
    rw [map_mul, map_mul, map_inv, map_inv]
    calc k = (scG v (u ^ m) * y * scG v (unif v ^ (j : ℤ)))⁻¹ * (y * scG v (unif v ^ (i : ℤ))) := by
          rw [e]; group
      _ = _ := by rw [sc_comm]; group
  have n1 := sc_KL.1 (ek ▸ hk)
  rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, norm_mul, norm_mul, norm_inv,
    norm_inv, norm_unif_zpow, norm_unif_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, norm_u hε hu, ← zpow_neg, ← zpow_neg,
    ← _root_.zpow_mul, ← zpow_add₀ (residueCard_ne_zero₄ v), ← zpow_add₀ (residueCard_ne_zero₄ v)] at n1
  have := (zpow_right_strictMono₀ (one_lt_residueCard₇ v)).injective (n1.trans (zpow_zero _).symm)
  have hi := i.2
  have hj := j.2
  have : m = 0 := by
    rcases lt_trichotomy m 0 with c | c | c
    · nlinarith
    · exact c
    · nlinarith
  subst this
  exact Fin.ext (by omega)
theorem conj_scalar_mul (c : (Fv F v)ˣ) (x z : GLv (Fin 2) v) : (scG v c * x)⁻¹ * z * (scG v c * x) = x⁻¹ * z * x := by
  rw [sc_comm, conj_mul_scalar]
theorem finite_fixedPoints_of_elliptic (hh : 0 < h) (hε : ‖ε.val‖ = 1) (hu : u = unif v ^ (h : ℤ) * ε) {g : GLv (Fin 2) v} (hg : SimpleTraceFormula.Ell g) :
    (FX (Subgroup.zpowers (scG v u)) (IntegralGLSubgroup v (Fin 2)) g).Finite := by
  obtain ⟨-, -, -, hC, -, hW⟩ := SimpleTraceFormula.conjugationProperFinitePlace_holds F v 2 (by norm_num)
  obtain ⟨C, Cc, hCx⟩ := hC {g} (IntegralGLSubgroup v (Fin 2) : Set (GLv (Fin 2) v)) isCompact_singleton integralGLSubgroup_compact (by simpa using hg)
  obtain ⟨Cs, hCs⟩ := Cc.elim_finite_subcover (fun c : GLv (Fin 2) v => {x | c⁻¹ * x ∈ IntegralGLSubgroup v (Fin 2)})
    (fun c => integralGLSubgroup_open.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by simp [one_mem]⟩)
  refine (Set.finite_range fun p : Fin h × Cs =>
    qq (Subgroup.zpowers (scG v u)) (IntegralGLSubgroup v (Fin 2)) (p.2.1 * scG v (unif v ^ (p.1 : ℤ)))).subset fun β hβ => ?_
  set x := β.out.out
  have hx : x⁻¹ * g * x ∈ IntegralGLSubgroup v (Fin 2) := hβ
  obtain ⟨k, hk, -⟩ := hW x
  have ek : Matrix.GeneralLinearGroup.scalar (Fin 2) (unif v) ^ k = scG v (unif v ^ k) := (map_zpow (scG v) _ _).symm
  rw [ek] at hk
  have hC' := hCx _ hk g rfl (by rw [conj_scalar_mul]; exact hx)
  obtain ⟨c, hc, hcx⟩ := Set.mem_iUnion₂.1 (hCs hC')
  obtain ⟨i, m, k₂, hk₂, e⟩ := scalar_uniformizer_zpow_decomposition hh hε hu (-k)
  have ht : scG v (u ^ m) ∈ Subgroup.zpowers (scG v u) := Subgroup.mem_zpowers_iff.2 ⟨m, (map_zpow _ _ _).symm⟩
  refine ⟨(i, ⟨c, hc⟩), (doubleCoset_eq_iff.2 ⟨_, ht, k₂ * (c⁻¹ * (scG v (unif v ^ k) * x)), mul_mem hk₂ hcx, ?_⟩).symm.trans (qq_out_out β)⟩
  have e2 : x = scG v (unif v ^ (-k)) * (scG v (unif v ^ k) * x) := by
    rw [← mul_assoc, ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one, one_mul]
  calc x = c * scG v (unif v ^ (-k)) * (c⁻¹ * (scG v (unif v ^ k) * x)) := by
        rw [← sc_comm]; nth_rewrite 1 [e2]; group
    _ = _ := by
      rw [e, show c * (scG v (u ^ m) * scG v (unif v ^ (i : ℤ)) * k₂) = (c * scG v (u ^ m)) * scG v (unif v ^ (i : ℤ)) * k₂
        by group, ← sc_comm (u ^ m) c]
      simp only
      group
theorem orbitSum_eulerPoincare_of_elliptic (hh : 0 < h) (hε : ‖ε.val‖ = 1) (hu : u = unif v ^ (h : ℤ) * ε) {g y : GLv (Fin 2) v} (hg : SimpleTraceFormula.Ell g)
    (hy : y⁻¹ * g * y ∈ IntegralGLSubgroup v (Fin 2)) : orb (Subgroup.zpowers (scG v u)) (IwahoriGL2 v) (fSt v) g = 2 * h := by
  have hu1 : ‖u.val‖ < 1 := by
    rw [norm_u hε hu]
    exact zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by simp; omega)
  have qc : ((ResidueRepresentatives₂ v).card : ℂ) = (qv v : ℂ) := by rw [← residueRepresentatives_spec.1]; push_cast; rfl
  have q0 : (qv v : ℂ) + 1 ≠ 0 := by
    have := residueCard_pos₃ v
    exact_mod_cast (by linarith : (qv v : ℝ) + 1 ≠ 0)
  have := (trG hu1 hy).orbCount (n := (ResidueRepresentatives₂ v).card + 1) card_integralGL_quotient_iwahori (by omega) (c := 2 / ((qv v : ℂ) + 1))
    (by push_cast; rw [qc]; field_simp) (finite_fixedPoints_of_elliptic hh hε hu hg) (StandardVertexOrbits v u h y) (mem_standardVertexOrbits hh hε hu hy)
  rw [card_standardVertexOrbits hε hu] at this
  exact this
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem exists_root_quadratic_hensel {ε : Fv F v} (h : ‖ε‖ < 1) : ∃ s, 1 + s + ε * s ^ 2 = 0 := by
  let S := {s : Fv F v | ‖s‖ ≤ 1}
  have : CompleteSpace S := (isCompact_int v).isClosed.completeSpace_coe
  have : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
  let T : S → S := fun s => ⟨-1 - ε * s.1 ^ 2, norm_sub_le_of_le_local (by simp) (by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ h.le (by positivity) (pow_le_one₀ (norm_nonneg _) s.2))⟩
  have hT : ContractingWith ‖ε‖₊ T := ⟨h, LipschitzWith.of_dist_le_mul fun s t => by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have : (T s).1 - (T t).1 = -(ε * (s.1 - t.1) * (s.1 + t.1)) := by simp only [T]; ring
    rw [this, norm_neg, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (norm_add_le_of_le_local s.2 t.2)⟩
  have := congrArg Subtype.val hT.fixedPoint_isFixedPt.eq
  exact ⟨(hT.fixedPoint T).1, by simp only [T] at this; linear_combination -this⟩
theorem charpoly_ne_zero_of_elliptic {g : GLv (Fin 2) v} (hg : SimpleTraceFormula.Ell g) (x : Fv F v) :
    x ^ 2 - (g.val 0 0 + g.val 1 1) * x + g.val.det ≠ 0 := fun e => by
  have r : g.val.charpoly.IsRoot x := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two]
    simpa [IsRoot] using e
  have := degree_eq_one_of_irreducible_of_root hg r
  rw [degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero, Matrix.charpoly_natDegree_eq_dim] at this
  simp at this
theorem tr_le {g : GLv (Fin 2) v} (hg : SimpleTraceFormula.Ell g) (hd : ‖g.val.det‖ = 1) : ‖g.val 0 0 + g.val 1 1‖ ≤ 1 := by
  by_contra c
  set t := g.val 0 0 + g.val 1 1
  have t1 : 1 < ‖t‖ := not_le.1 c
  have t0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  set D := g.val.det
  have d0 : ‖D / t ^ 2‖ < 1 := by
    rw [norm_div, hd, norm_pow, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨s, hs⟩ := exists_root_quadratic_hensel d0
  refine charpoly_ne_zero_of_elliptic hg (-(D / t) * s) ?_
  have : (-(D / t) * s) ^ 2 - t * (-(D / t) * s) + D = D * (1 + s + D / t ^ 2 * s ^ 2) := by
    field_simp
    ring
  rw [this, hs, mul_zero]
theorem exists_conj_mem_integralGL_of_elliptic {g : GLv (Fin 2) v} (hg : SimpleTraceFormula.Ell g) (hd : ‖g.val.det‖ = 1) : ∃ y : GLv (Fin 2) v, y⁻¹ * g * y ∈ IntegralGLSubgroup v (Fin 2) := by
  have c0 : g.val 1 0 ≠ 0 := fun e => charpoly_ne_zero_of_elliptic hg (g.val 0 0) (by rw [val_det_fin_two, e]; ring)
  have D0 : g.val.det ≠ 0 := det_ne g
  set y := mk2 1 (g.val 0 0) 0 (g.val 1 0) (by simpa using c0)
  set C := mk2 0 (-g.val.det) 1 (g.val 0 0 + g.val 1 1) (by simpa using D0)
  have e : g * y = y * C := by
    refine ext2 ?_ ?_ ?_ ?_ <;> simp [val_mul_fin_two_apply, y, C, val_det_fin_two] <;> ring
  refine ⟨y, ?_⟩
  rw [mul_assoc, e, inv_mul_cancel_left]
  refine mem_K2.2 ⟨⟨by simp [C], ?_, by simp [C], ?_⟩, ?_⟩
  · simpa [C] using hd.le
  · simpa [C] using tr_le hg hd
  · simpa [C, Matrix.det_fin_two_of] using hd
end HilbertGaloisRepresentation
end
end
end
section
section
open scoped Classical
open MeasureTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem fSt_out {z : GLv (Fin 2) v} (h : z ∉ IntegralGLSubgroup v (Fin 2)) : fSt v z = 0 := by
  have : z ∉ IwahoriGL2 v := fun c => h (iwahoriGL2_le_integralGL c)
  simp [fSt, h, this]
theorem conj_mem_integralGL_iff {z k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : k⁻¹ * z * k ∈ IntegralGLSubgroup v (Fin 2) ↔ z ∈ IntegralGLSubgroup v (Fin 2) := by
  rw [Subgroup.mul_mem_cancel_right _ hk, Subgroup.mul_mem_cancel_left _ (inv_mem hk)]
theorem hf_St : IsComplexHeckeFunction (IwahoriGL2 v) (fSt v) := by
  refine ⟨fun a ha g => ?_, ?_⟩
  · have hk := iwahoriGL2_le_integralGL ha
    simp only [fSt, Subgroup.mul_mem_cancel_left _ ha, Subgroup.mul_mem_cancel_right _ ha,
      Subgroup.mul_mem_cancel_left _ hk, Subgroup.mul_mem_cancel_right _ hk, and_self]
  · have fi : Finite (IwahoriCosetSpace₂ v) := Nat.finite_of_card_ne_zero (by rw [card_integralGL_quotient_iwahori]; omega)
    refine (Set.finite_range fun k : IwahoriCosetSpace₂ v => ((k.out.1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IwahoriGL2 v)).subset fun δ hδ => ?_
    have hk : δ.out ∈ IntegralGLSubgroup v (Fin 2) := by
      by_contra c
      exact hδ (fSt_out c)
    refine ⟨((⟨δ.out, hk⟩ : IntegralGLSubgroup v (Fin 2)) : IwahoriCosetSpace₂ v), ?_⟩
    have m := iwahoriCoset_eq_iff.1 (QuotientGroup.out_eq' ((⟨δ.out, hk⟩ : IntegralGLSubgroup v (Fin 2)) : IwahoriCosetSpace₂ v))
    exact (QuotientGroup.eq.2 m).trans (QuotientGroup.out_eq' δ)
section
variable {t : GLv (Fin 2) v} {n : Fv F v → GLv (Fin 2) v} (h01 : t.val 0 1 = 0) (h10 : t.val 1 0 = 0)
  (hn : ∀ x, (n x).val = !![1, x; 0, 1])
include h01 h10 hn
theorem mul_unipotent_val_entries (x : Fv F v) : (t * n x).val 0 0 = t.val 0 0 ∧ (t * n x).val 0 1 = t.val 0 0 * x ∧
    (t * n x).val 1 0 = 0 ∧ (t * n x).val 1 1 = t.val 1 1 := by
  simp [val_mul_fin_two_apply, hn, h01, h10]
theorem M_det (x : Fv F v) : (t * n x).val.det = t.val 0 0 * t.val 1 1 := by
  obtain ⟨a, b, c, d⟩ := mul_unipotent_val_entries h01 h10 hn x
  rw [val_det_fin_two, a, b, c, d]; ring
theorem M_out (hc : ¬ (‖t.val 0 0‖ = 1 ∧ ‖t.val 1 1‖ = 1)) (x : Fv F v) : t * n x ∉ IntegralGLSubgroup v (Fin 2) := fun h => by
  obtain ⟨⟨a, -, -, d⟩, e⟩ := mem_K2.1 h
  rw [(mul_unipotent_val_entries h01 h10 hn x).1] at a
  rw [(mul_unipotent_val_entries h01 h10 hn x).2.2.2] at d
  rw [M_det h01 h10 hn, norm_mul] at e
  refine hc ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg (t.val 0 0), norm_nonneg (t.val 1 1)]
theorem M_K (ha : ‖t.val 0 0‖ = 1) (hd : ‖t.val 1 1‖ = 1) (x : Fv F v) : t * n x ∈ IntegralGLSubgroup v (Fin 2) ↔ ‖x‖ ≤ 1 := by
  obtain ⟨a, b, c, d⟩ := mul_unipotent_val_entries h01 h10 hn x
  rw [mem_K2, a, b, c, d, M_det h01 h10 hn, norm_mul, norm_mul, ha, hd, one_mul, one_mul]
  simp
theorem w10 (x : Fv F v) : ((w0 v)⁻¹ * (t * n x) * w0 v).val 1 0 = t.val 0 0 * x := by
  obtain ⟨a, b, c, d⟩ := mul_unipotent_val_entries h01 h10 hn x
  rw [w0_inv]
  simp only [val_mul_fin_two_apply _ (w0 v), val_mul_fin_two_apply (w0 v)]
  simp [w0, a, b, c, d]
theorem k10 (r x : Fv F v) : ((kr r)⁻¹ * (t * n x) * kr r).val 1 0 =
    r * (t.val 1 1 - t.val 0 0 - t.val 0 0 * x * r) := by
  obtain ⟨a, b, c, d⟩ := mul_unipotent_val_entries h01 h10 hn x
  rw [paramElement_inv_eq_neg]
  simp only [val_mul_fin_two_apply _ (kr r), val_mul_fin_two_apply (kr (-r))]
  simp [kr, a, b, c, d]
  ring
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MeasureTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
abbrev OO (v : Pl F) : Set (Fv F v) := {x | ‖x‖ ≤ 1}
abbrev PP (v : Pl F) : Set (Fv F v) := {x | ‖x‖ ≤ (qv v)⁻¹}
variable (ν : Measure (Fv F v)) [ν.IsAddHaarMeasure]
theorem fin_O : ν (OO v) ≠ ⊤ := (isCompact_int v).measure_lt_top.ne
theorem vol_O : ν.real (OO v) = qv v * ν.real (PP v) := by
  rw [measureReal_def, measureReal_def, addHaar_unitBall_eq_residueCard_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (residueCard_pos₃ v).le]
theorem int_term {S : Set (Fv F v)} (hS : MeasurableSet S) (hSO : S ⊆ OO v) {f : Fv F v → ℂ} (c : ℂ)
    (hf : ∀ x, f x = (if ‖x‖ ≤ 1 then c else 0) - if x ∈ S then 1 else 0) :
    ∫ x, f x ∂ν = c * ν.real (OO v) - ν.real S := by
  have hO : MeasurableSet (OO v) := meas_ball 1
  have fS : ν S ≠ ⊤ := ne_top_of_le_ne_top (fin_O ν) (measure_mono hSO)
  have e : f = fun x => (OO v).indicator (fun _ => c) x - S.indicator (fun _ => (1 : ℂ)) x := by
    funext x
    rw [hf x]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [e, integral_sub ((integrableOn_const (fin_O ν)).integrable_indicator hO)
    ((integrableOn_const fS).integrable_indicator hS), integral_indicator_const _ hO, integral_indicator_const _ hS]
  simp [mul_comm]
def IwahoriConjugateLocus (a d r : Fv F v) : Set (Fv F v) := {x | ‖x‖ ≤ 1 ∧ ‖r * (d - a - a * x * r)‖ < 1}
theorem Sr_meas (a d r : Fv F v) : MeasurableSet (IwahoriConjugateLocus a d r) := by
  refine (meas_ball 1).inter ?_
  have : Continuous fun x : Fv F v => ‖r * (d - a - a * x * r)‖ :=
    continuous_norm.comp (continuous_const.mul (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)))
  exact (isOpen_lt this continuous_const).measurableSet
theorem Sr_sub (a d r : Fv F v) : IwahoriConjugateLocus a d r ⊆ OO v := fun _ h => h.1
theorem Sr_small {a d r : Fv F v} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (hr : ‖r‖ < 1) : IwahoriConjugateLocus a d r = OO v := by
  refine Set.Subset.antisymm (Sr_sub a d r) fun x hx => ⟨hx, ?_⟩
  have hx' : ‖x‖ ≤ 1 := hx
  have : ‖d - a - a * x * r‖ ≤ 1 := by
    refine norm_sub_le_of_le_local (norm_sub_le_of_le_local hd.le ha.le) ?_
    rw [norm_mul, norm_mul, ha, one_mul]
    exact mul_le_one₀ hx' (norm_nonneg _) hr.le
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) this) hr
theorem Sr_unit {a d r : Fv F v} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (hr : ‖r‖ = 1) :
    ν.real (IwahoriConjugateLocus a d r) = ν.real (PP v) := by
  have a0 : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have r0 : r ≠ 0 := norm_pos_iff.1 (by rw [hr]; exact one_pos)
  set b := (d - a) / (a * r)
  have hb : ‖b‖ ≤ 1 := by
    simp only [b]
    rw [norm_div, norm_mul, ha, hr, one_mul, div_one]
    exact norm_sub_le_of_le_local hd.le ha.le
  have key : ∀ x : Fv F v, ‖r * (d - a - a * x * r)‖ = ‖x - b‖ := fun x => by
    have : r * (d - a - a * x * r) = -(a * r ^ 2) * (x - b) := by
      simp only [b]; field_simp; ring
    rw [this, norm_mul, norm_neg, norm_mul, norm_pow, ha, hr]
    simp
  have e : IwahoriConjugateLocus a d r = (fun x => -b + x) ⁻¹' PP v := by
    ext x
    simp only [IwahoriConjugateLocus, Set.mem_ofPred_eq, Set.mem_preimage, key, neg_add_eq_sub, ← norm_lt_one_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    simpa using norm_add_le_of_le_local h.le hb
  rw [e, measureReal_def, measureReal_def, measure_preimage_add]
theorem sum_Sr {a d : Fv F v} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ∑ r ∈ ResidueRepresentatives₂ v, ν.real (IwahoriConjugateLocus a d r) = ν.real (OO v) + ((ResidueRepresentatives₂ v).card - 1) * ν.real (PP v) := by
  obtain ⟨r₀, h₀, l₀⟩ := residueRepresentatives_spec.2.2.2 (0 : Fv F v) (by simp)
  rw [zero_sub, norm_neg] at l₀
  rw [← Finset.add_sum_erase _ _ h₀, Sr_small ha hd l₀, Finset.sum_congr rfl (g := fun _ => ν.real (PP v)),
    Finset.sum_const, Finset.card_erase_of_mem h₀, nsmul_eq_mul]
  · have : 1 ≤ (ResidueRepresentatives₂ v).card := Finset.card_pos.2 ⟨_, h₀⟩
    push_cast [this]
    rfl
  · intro r hr
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hr
    refine Sr_unit ν ha hd (le_antisymm (residueRepresentatives_spec.2.1 r hm) (not_lt.1 fun c => hne ?_))
    exact residueRepresentatives_spec.2.2.1 _ hm _ h₀ (by rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_local c (by rwa [norm_neg]))
section
variable {t : GLv (Fin 2) v} {n : Fv F v → GLv (Fin 2) v} (h01 : t.val 0 1 = 0) (h10 : t.val 1 0 = 0)
  (hn : ∀ x, (n x).val = !![1, x; 0, 1])
include h01 h10 hn
theorem fst_form (ha : ‖t.val 0 0‖ = 1) (hd : ‖t.val 1 1‖ = 1) {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (x : Fv F v) :
    fSt v (k⁻¹ * (t * n x) * k) = (if ‖x‖ ≤ 1 then 2 / ((qv v : ℂ) + 1) else 0) -
      if ‖x‖ ≤ 1 ∧ ‖(k⁻¹ * (t * n x) * k).val 1 0‖ < 1 then 1 else 0 := by
  simp only [fSt, mem_iwahoriGL2, conj_mem_integralGL_iff hk, M_K h01 h10 hn ha hd]
theorem hyp_int : ∑ᶠ k : IwahoriCosetSpace₂ v, ∫ x, fSt v ((k.out : GLv (Fin 2) v)⁻¹ * (t * n x) * k.out) ∂ν = 0 := by
  by_cases hc : ‖t.val 0 0‖ = 1 ∧ ‖t.val 1 1‖ = 1
  · obtain ⟨ha, hd⟩ := hc
    have inv : ∀ a b : IntegralGLSubgroup v (Fin 2), a.1⁻¹ * b.1 ∈ IwahoriGL2 v →
        (∫ x, fSt v (a.1⁻¹ * (t * n x) * a.1) ∂ν) = ∫ x, fSt v (b.1⁻¹ * (t * n x) * b.1) ∂ν := fun a b h => by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      have e : b.1⁻¹ * (t * n x) * b.1 = (a.1⁻¹ * b.1)⁻¹ * (a.1⁻¹ * (t * n x) * a.1) * (a.1⁻¹ * b.1) := by group
      rw [e, (hf_St.1 _ h _).2, (hf_St.1 _ (inv_mem h) _).1]
    rw [finsum_integralGL_quotient_iwahori (fun k : IntegralGLSubgroup v (Fin 2) => ∫ x, fSt v (k.1⁻¹ * (t * n x) * k.1) ∂ν) inv]
    set c : ℂ := 2 / ((qv v : ℂ) + 1)
    have tw : ∫ x, fSt v ((w0 v)⁻¹ * (t * n x) * w0 v) ∂ν = c * ν.real (OO v) - ν.real (PP v) :=
      int_term ν (meas_ball _) (fun x hx => le_trans hx (inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le)) c fun x => by
        rw [fst_form h01 h10 hn ha hd w0_K, w10 h01 h10 hn, norm_mul, ha, one_mul]
        congr 1
        simp only [Set.mem_ofPred_eq, ← norm_lt_one_iff]
        exact if_congr ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩ rfl rfl
    have tr : ∀ r : ResidueRepresentatives₂ v, ∫ x, fSt v ((kr r.1)⁻¹ * (t * n x) * kr r.1) ∂ν =
        c * ν.real (OO v) - ν.real (IwahoriConjugateLocus (t.val 0 0) (t.val 1 1) r.1) := fun r =>
      int_term ν (Sr_meas _ _ _) (Sr_sub _ _ _) c fun x => by
        rw [fst_form h01 h10 hn ha hd (kr_mem_integralGL2 (residueRepresentatives_spec.2.1 _ r.2)), k10 h01 h10 hn]
        congr 1
        exact if_congr Iff.rfl rfl rfl
    have qc : ((ResidueRepresentatives₂ v).card : ℂ) = (qv v : ℂ) := by rw [← residueRepresentatives_spec.1]; push_cast; rfl
    have q0 : (qv v : ℂ) + 1 ≠ 0 := by
      have := residueCard_pos₃ v
      exact_mod_cast (by linarith : (qv v : ℝ) + 1 ≠ 0)
    have hcq : c * ((qv v : ℂ) + 1) = 2 := by simp only [c]; field_simp
    simp only [rp]
    rw [tw, Finset.sum_congr rfl fun r _ => tr r, Finset.sum_sub_distrib, Finset.sum_const,
      ← Complex.ofReal_sum, Finset.sum_coe_sort (ResidueRepresentatives₂ v) fun r => ν.real (IwahoriConjugateLocus (t.val 0 0) (t.val 1 1) r), sum_Sr ν ha hd,
      vol_O ν]
    simp only [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, qc]
    have rc := residueRepresentatives_spec (v := v).1
    rw [rc]
    push_cast
    linear_combination (qv v : ℂ) * ν.real (PP v) * hcq
  · have : ∀ (k : IwahoriCosetSpace₂ v) x, fSt v ((k.out : GLv (Fin 2) v)⁻¹ * (t * n x) * k.out) = 0 := fun k x =>
      fSt_out fun c => M_out h01 h10 hn hc x ((conj_mem_integralGL_iff k.out.2).1 c)
    simp [this]
end
end HilbertGaloisRepresentation
end
end
end
section
section
open scoped Classical
open Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
open SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem ell_comp : SimpleTraceFormula.Ell (mk2 0 (unif v).val 1 0 (by simp) : GLv (Fin 2) v) := by
  unfold SimpleTraceFormula.Ell
  have e : (mk2 0 (unif v).val 1 0 (by simp) : GLv (Fin 2) v).val.charpoly = X ^ 2 + C (-(unif v).val) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, mkFinTwo_val, Matrix.det_fin_two_of]
    simp
  rw [e]
  have mon : (X ^ 2 + C (-(unif v).val) : (Fv F v)[X]).Monic := monic_X_pow_add_C _ (by norm_num)
  have nd : (X ^ 2 + C (-(unif v).val) : (Fv F v)[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [nd]) (by rw [nd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have r := (mem_roots'.1 hx).2
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at r
  have e2 : x ^ 2 = (unif v).val := by linear_combination r
  have x0 : x ≠ 0 := fun c => by simp [c] at e2; exact (unif v).ne_zero e2.symm
  obtain ⟨k, hk⟩ := exists_norm_zpow x0
  have e3 := congrArg norm e2
  rw [norm_pow, hk, norm_unif, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_neg_one] at e3
  have := (zpow_right_strictMono₀ (one_lt_residueCard₇ v)).injective e3
  push_cast at this
  omega
section
variable {D : Type} [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D]
  [IsModuleTopology (Fv F v) D]
abbrev unitNormAbs (a : Dˣ) : ℝ := ‖Algebra.norm (Fv F v) (a : D)‖
variable (v) in
theorem nD_map_mul (a b : Dˣ) : unitNormAbs (v := v) (a * b) = unitNormAbs (v := v) a * unitNormAbs (v := v) b := by
  simp [unitNormAbs, map_mul]
variable (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (cen : Algebra.IsCentral (Fv F v) D) (fin : Module.finrank (Fv F v) D = 2 ^ 2)
include hdiv cen fin
theorem exNu : ∃ ν : Dˣ →* Multiplicative ℤ, (∀ a, unitNormAbs (v := v) a = qv v ^ (-2 * (ν a).toAdd)) ∧ ∃ π, (ν π).toAdd = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, npow, -, -, -, mf, -⟩ := SimpleTraceFormula.div F v 2 D (by norm_num) hdiv cen fin
  have q0 : (0 : ℝ) < qv v := residueCard_pos₃ v
  have ex : ∀ a : Dˣ, ∃ k : ℤ, unitNormAbs (v := v) a = qv v ^ (-2 * k) := fun a => by
    have n0 : Algebra.norm (Fv F v) (a : D) ≠ 0 := (a.isUnit.map (Algebra.norm (Fv F v))).ne_zero
    have e := npow (a : D)
    have r0 : reducedNorm₂ 2 (Fv F v) (a : D) ≠ 0 := fun c => n0 (by rw [← e, c]; simp)
    obtain ⟨j, hj⟩ := exists_norm_zpow r0
    refine ⟨-j, ?_⟩
    rw [unitNormAbs, ← e, norm_pow, hj, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1
    push_cast
    ring
  choose f hf using ex
  have inj := (zpow_right_strictMono₀ (one_lt_residueCard₇ v)).injective
  have fm : ∀ a b, f (a * b) = f a + f b := fun a b => by
    have := hf (a * b)
    rw [nD_map_mul, hf a, hf b, ← zpow_add₀ q0.ne'] at this
    have := inj this
    omega
  refine ⟨MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a)) fun a b => by rw [fm]; rfl, fun a => hf a, ?_⟩
  obtain ⟨g', hg'⟩ := SimpleTraceFormula.emb F v 2 D (by norm_num) hdiv cen fin _ (ell_comp (v := v))
  refine ⟨g', ?_⟩
  have d := (mf _ _ hg').2.2.2.1
  rw [mkFinTwo_val, Matrix.det_fin_two_of] at d
  have e := npow (g' : D)
  rw [← d] at e
  have h1 := hf g'
  rw [unitNormAbs, ← e, norm_pow, show (0 : Fv F v) * 0 - (unif v).val * 1 = -(unif v).val by ring, norm_neg, norm_unif,
    ← zpow_neg_one, ← zpow_natCast, ← _root_.zpow_mul] at h1
  have := inj h1
  change f g' = 1
  push_cast at this
  omega
end
section
variable {D : Type} [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D]
  (fin : Module.finrank (Fv F v) D = 2 ^ 2) {ν : Dˣ →* Multiplicative ℤ}
  (hν : ∀ a, unitNormAbs (v := v) a = qv v ^ (-2 * (ν a).toAdd))
include hν
theorem mem_ker {a : Dˣ} : a ∈ ν.ker ↔ unitNormAbs (v := v) a = 1 := by
  rw [hν, MonoidHom.mem_ker]
  constructor
  · intro h
    rw [h]; simp
  · intro h
    have := (zpow_right_strictMono₀ (one_lt_residueCard₇ v)).injective (h.trans (zpow_zero _).symm)
    have e : (ν a).toAdd = 0 := by omega
    exact Multiplicative.toAdd.injective e
include fin
theorem nu_sc {c : (Fv F v)ˣ} {w : ℤ} (hc : ‖c.val‖ = qv v ^ (-w)) : (ν (scD v D c)).toAdd = 2 * w := by
  have e := hν (scD v D c)
  have : unitNormAbs (v := v) (scD v D c) = qv v ^ (-w * 4) := by
    simp only [unitNormAbs, scD, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
    rw [Algebra.norm_algebraMap, fin, norm_pow, hc, ← zpow_natCast, ← _root_.zpow_mul]
    norm_num
  rw [this] at e
  have := (zpow_right_strictMono₀ (one_lt_residueCard₇ v)).injective e
  omega
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {D : Type} [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D]
  (fin : Module.finrank (Fv F v) D = 2 ^ 2) {ν : Dˣ →* Multiplicative ℤ}
  (hν : ∀ a, unitNormAbs (v := v) a = qv v ^ (-2 * (ν a).toAdd)) {π : Dˣ} (hπ : (ν π).toAdd = 1)
include fin hν hπ
theorem index_zpowers_scalarUnit_sup_ker {u : (Fv F v)ˣ} {w : ℕ} (hw : 0 < w) (hu : ‖u.val‖ = qv v ^ (-(w : ℤ))) :
    (Subgroup.zpowers (scD v D u) ⊔ ν.ker).index = 2 * w := by
  have nz : NeZero (2 * w) := ⟨by omega⟩
  have hs := nu_sc fin hν hu
  set f : Dˣ →* Multiplicative (ZMod (2 * w)) := (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (2 * w)))).comp ν with hf
  have fa : ∀ x, f x = Multiplicative.ofAdd (((ν x).toAdd : ℤ) : ZMod (2 * w)) := fun _ => rfl
  have e : Subgroup.zpowers (scD v D u) ⊔ ν.ker = f.ker := by
    refine le_antisymm (sup_le ?_ fun x hx => ?_) fun x hx => ?_
    · refine (Subgroup.zpowers_le).2 ?_
      have z : (((2 * (w : ℤ)) : ℤ) : ZMod (2 * w)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * w)
      rw [MonoidHom.mem_ker, fa, hs, z]
      rfl
    · rw [MonoidHom.mem_ker, fa, MonoidHom.mem_ker.1 hx]
      simp
    · rw [MonoidHom.mem_ker, fa] at hx
      have h0 : (((ν x).toAdd : ℤ) : ZMod (2 * w)) = 0 := hx
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
      have hy : x * (scD v D u ^ c)⁻¹ ∈ ν.ker := by
        refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
        rw [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, hs, hc]
        simp
        ring
      have := Subgroup.mul_mem _ ((le_sup_right : ν.ker ≤ _) hy)
        ((le_sup_left : Subgroup.zpowers (scD v D u) ≤ _) (Subgroup.zpow_mem_zpowers (scD v D u) c))
      simpa using this
  have sj : Function.Surjective f := fun z => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    refine ⟨π ^ n, ?_⟩
    rw [fa, map_zpow, toAdd_zpow, hπ]
    exact Multiplicative.toAdd.injective (by simpa using hn)
  rw [e, Subgroup.index_ker, MonoidHom.range_eq_top.2 sj, Subgroup.card_top, Nat.card_eq_fintype_card]
  simp
theorem mem_Win [TopologicalSpace D] {x : Dˣ} : x ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D ↔ 0 ≤ (ν x).toAdd ∧ (ν x).toAdd < 2 := by
  have q1 := one_lt_residueCard₇ v
  have e : ‖Algebra.norm (Fv F v) (x : D)‖ = qv v ^ (-2 * (ν x).toAdd) := hν x
  simp only [SimpleTraceFormula.UniformizerFundamentalDomain, Set.mem_ofPred_eq, e, fin]
  rw [show ((qv v) ^ (2 ^ 2))⁻¹ = qv v ^ (-4 : ℤ) by rw [zpow_neg]; norm_cast,
    zpow_lt_zpow_iff_right₀ q1, show (1 : ℝ) = qv v ^ (0 : ℤ) from (zpow_zero _).symm, zpow_le_zpow_iff_right₀ q1]
  omega
theorem kerTop [TopologicalSpace D] (tg : IsTopologicalGroup Dˣ) (wc : IsCompact (SimpleTraceFormula.UniformizerFundamentalDomain v D)) (wo : IsOpen (SimpleTraceFormula.UniformizerFundamentalDomain v D)) :
    IsOpen (ν.ker : Set Dˣ) ∧ IsCompact (ν.ker : Set Dˣ) := by
  have e : (ν.ker : Set Dˣ) = SimpleTraceFormula.UniformizerFundamentalDomain v D ∩ (fun x => π * x) ⁻¹' SimpleTraceFormula.UniformizerFundamentalDomain v D := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_inter_iff, Set.mem_preimage, mem_Win fin hν hπ, map_mul, toAdd_mul, hπ]
    constructor
    · intro h
      simp [h]
    · intro h
      exact Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
  have op : IsOpen (ν.ker : Set Dˣ) := by
    rw [e]
    exact wo.inter (wo.preimage (continuous_const.mul continuous_id))
  refine ⟨op, wc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) ?_⟩
  rw [e]
  exact Set.inter_subset_left
end HilbertGaloisRepresentation
end
end
end
section
section
open scoped Classical
open MulAction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
open SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {Γ : Type} [Group Γ]
theorem hfS {I L : Subgroup Γ} (hI : I ≤ L) (fi : Finite (L ⧸ I.subgroupOf L)) : IsComplexHeckeFunction I ((L : Set Γ).indicator 1 : Γ → ℂ) := by
  refine ⟨fun a ha g => ?_, ?_⟩
  · have hk := hI ha
    simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hk,
      Subgroup.mul_mem_cancel_right _ hk, Pi.one_apply, and_self]
  · refine (Set.finite_range fun k : L ⧸ I.subgroupOf L => ((k.out.1 : Γ) : Γ ⧸ I)).subset fun δ hδ => ?_
    have hk : δ.out ∈ L := by
      by_contra c
      exact hδ (by simp [Set.indicator_apply, c])
    refine ⟨((⟨δ.out, hk⟩ : L) : L ⧸ I.subgroupOf L), ?_⟩
    have m := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨δ.out, hk⟩ : L) : L ⧸ I.subgroupOf L))
    rw [Subgroup.mem_subgroupOf] at m
    exact (QuotientGroup.eq.2 m).trans (QuotientGroup.out_eq' δ)
theorem hkc_indicator_one_apply_of_fixed {V : Type} [AddCommGroup V] [Module ℂ V] (L : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) {x : V}
    (hx : ∀ a ∈ L, ρ a x = x) : complexHeckeOperator L ρ ((L : Set Γ).indicator 1) x = x := by
  set e₁ : Γ ⧸ L := ((1 : Γ) : Γ ⧸ L)
  have o : e₁.out ∈ L := by
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' e₁)
    simpa using L.inv_mem this
  have e : complexHeckeOperator L ρ ((L : Set Γ).indicator 1) = ρ e₁.out := by
    unfold complexHeckeOperator
    rw [finsum_eq_single _ e₁ fun δ hδ => ?_]
    · simp [Set.indicator_apply, o]
    · have : δ.out ∉ L := fun c => hδ ((QuotientGroup.out_eq' δ).symm.trans
        (QuotientGroup.eq.2 (by simpa using L.inv_mem c)))
      simp [Set.indicator_apply, this]
  rw [e, hx _ o]
theorem orb_zero {T K : Subgroup Γ} {f : Γ → ℂ} {g : Γ} (h : ∀ x, f (x⁻¹ * g * x) = 0) : orb T K f g = 0 := by
  unfold orb weightedOrbitSum₃
  simp [h]
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem zp {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {n : ℤ} (h : a ^ n = 1) : n = 0 := by
  by_contra c
  rcases lt_or_gt_of_ne c with c | c
  · have := one_lt_zpow_of_neg₀ h0 h1 c; linarith
  · have := zpow_lt_one₀ h0 h1 c; linarith
theorem det_val_conj (x g : GLv (Fin 2) v) : (x⁻¹ * g * x).val.det = g.val.det := by
  have : (x⁻¹).val.det * x.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  linear_combination g.val.det * this
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
open SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {D : Type} [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D]
  [IsModuleTopology (Fv F v) D]
theorem scalarUnit_mul_comm (c : (Fv F v)ˣ) (x : Dˣ) : scD v D c * x = x * scD v D c :=
  Units.ext (Algebra.commutes _ _)
variable (fin : Module.finrank (Fv F v) D = 2 ^ 2) {ν : Dˣ →* Multiplicative ℤ}
  (hν : ∀ a, unitNormAbs (v := v) a = qv v ^ (-2 * (ν a).toAdd)) {π : Dˣ} (hπ : (ν π).toAdd = 1)
include fin hν
theorem eq_zero_of_scalarUnit_zpow_mem_ker {u : (Fv F v)ˣ} {w : ℤ} (hw : w ≠ 0) (hu : ‖u.val‖ = qv v ^ (-w)) {n : ℤ}
    (h : scD v D u ^ n ∈ ν.ker) : n = 0 := by
  have e := MonoidHom.mem_ker.1 h
  rw [map_zpow] at e
  have := congrArg Multiplicative.toAdd e
  rw [toAdd_zpow, nu_sc fin hν hu, toAdd_one] at this
  simpa [hw] using this
theorem orbitSum_indicator_ker_eq_mul_eulerPoincare (hπ : (ν π).toAdd = 1) (npow : ∀ x : D, reducedNorm₂ 2 (Fv F v) x ^ 2 = Algebra.norm (Fv F v) x)
    (mf : ∀ (g : GLv (Fin 2) v) (g' : Dˣ), Match g g' → SimpleTraceFormula.Ell g ∧ g.val.det = reducedNorm₂ 2 (Fv F v) g'.val)
    (tg : IsTopologicalGroup Dˣ) (kc : IsCompact (ν.ker : Set Dˣ)) (J : Subgroup Dˣ) (hJ : J ≤ ν.ker)
    (Jo : IsOpen (J : Set Dˣ)) (Jn : J.Normal) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ u : (Fv F v)ˣ, ‖(u : Fv F v)‖ < 1 →
    Finite (Dˣ ⧸ (Subgroup.zpowers (scD v D u) ⊔ J)) ∧ (∀ n : ℤ, scD v D u ^ n ∈ J → n = 0) ∧
    (∀ n : ℤ, scG v u ^ n ∈ IwahoriGL2 v → n = 0) ∧ ((∃ a ∈ J, ∃ b ∈ IwahoriGL2 v, ∃ h : ℕ, scD v D u = scD v D (SymplecticTransfer.unif v) ^ h * a ∧
      scG v u = scG v (SymplecticTransfer.unif v) ^ h * b) → ∀ g g', Match g g' →
      orb (Subgroup.zpowers (scD v D u)) J ((ν.ker : Set Dˣ).indicator 1) g' =
        κ * orb (Subgroup.zpowers (scG v u)) (IwahoriGL2 v) (fSt v) g) := by
  have : CompactSpace ν.ker := isCompact_iff_compactSpace.1 kc
  have fi : Finite (ν.ker ⧸ J.subgroupOf ν.ker) := Subgroup.quotient_finite_of_isOpen _ (Jo.preimage continuous_subtype_val)
  have k0 : J.relIndex ν.ker ≠ 0 := Subgroup.index_ne_zero_of_finite
  have kn : ν.ker.Normal := inferInstance
  refine ⟨(J.relIndex ν.ker : ℂ), by exact_mod_cast k0, fun u hu => ?_⟩
  have u0 : 0 < ‖u.val‖ := norm_pos_iff.2 u.ne_zero
  obtain ⟨k, hk⟩ := exists_norm_zpow u.ne_zero
  have q1 := one_lt_residueCard₇ v
  have kneg : k < 0 := by
    rw [hk] at hu
    by_contra c
    have := one_le_zpow₀ q1.le (not_lt.1 c)
    linarith
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, k = -(w : ℤ) := ⟨(-k).toNat, by omega⟩
  have hw : 0 < w := by omega
  have cen : ∀ t ∈ Subgroup.zpowers (scD v D u), ∀ x, t * x = x * t := fun t ht x => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
    rw [← map_zpow]
    exact scalarUnit_mul_comm _ _
  have fr : ∀ t ∈ Subgroup.zpowers (scD v D u), t ∈ ν.ker → t = 1 := fun t ht h => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
    rw [eq_zero_of_scalarUnit_zpow_mem_ker fin hν (w := w) (by omega) hk h, zpow_zero]
  have ix := idx (J := J) cen fr hJ
  rw [index_zpowers_scalarUnit_sup_ker fin hν hπ hw hk] at ix
  have i0 : (Subgroup.zpowers (scD v D u) ⊔ J).index ≠ 0 := by
    rw [ix]; exact mul_ne_zero k0 (by omega)
  refine ⟨Nat.finite_of_card_ne_zero i0, fun n h => eq_zero_of_scalarUnit_zpow_mem_ker fin hν (w := w) (by omega) hk (hJ h), fun n h => ?_, ?_⟩
  · rw [← map_zpow] at h
    have := sc_KL.1 (iwahoriGL2_le_integralGL h)
    rw [Units.val_zpow_eq_zpow_val, norm_zpow] at this
    exact zp u0 hu this
  · rintro ⟨a, ha, b, hb, h, e1, e2⟩ g g' hm
    set ε : (Fv F v)ˣ := (unif v ^ h)⁻¹ * u with hε'
    have hu' : u = unif v ^ (h : ℤ) * ε := by simp [ε]
    have bε : b = scG v ε := by
      rw [hε', map_mul, map_inv, map_pow, e2]; group
    have hε : ‖ε.val‖ = 1 := sc_KL.1 (bε ▸ iwahoriGL2_le_integralGL hb)
    have hw' : h = w := by
      have := (zpow_right_strictMono₀ q1).injective ((norm_u hε hu').symm.trans hk)
      omega
    subst hw'
    obtain ⟨he, hd⟩ := mf g g' hm
    have nd : ‖g.val.det‖ ^ 2 = unitNormAbs (v := v) g' := by rw [hd, ← norm_pow, npow]
    rw [orb_indicator_eq_ite_index cen fr hJ i0]
    by_cases hg : g' ∈ ν.ker
    · have d1 : ‖g.val.det‖ = 1 := by
        have := (mem_ker hν).1 hg
        rw [this] at nd
        nlinarith [norm_nonneg g.val.det]
      obtain ⟨y, hy⟩ := exists_conj_mem_integralGL_of_elliptic he d1
      rw [if_pos hg, orbitSum_eulerPoincare_of_elliptic hw hε hu' he hy, ix]
      push_cast
      ring
    · rw [if_neg hg, orb_zero fun x => fSt_out fun c => hg ?_, mul_zero]
      have := (mem_K2.1 c).2
      rw [det_val_conj] at this
      rw [this] at nd
      exact (mem_ker hν).2 (by rw [← nd]; norm_num)
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
open SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
theorem exists_normOne_pair_eulerPoincare (hC : OrbitalVanishingOfConstantTerm) {F : Type} [Field F] [NumberField F] {v : Pl F}
    {D : Type} [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D]
    [IsModuleTopology (Fv F v) D] (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (cen : Algebra.IsCentral (Fv F v) D)
    (fin : Module.finrank (Fv F v) D = 2 ^ 2) : ∃ K : Subgroup Dˣ,
    (∀ a : Dˣ, a ∈ K ↔ ‖Algebra.norm (Fv F v) (a : D)‖ = 1) ∧
    ∀ z, Pair K ((K : Set Dˣ).indicator 1) K (IwahoriGL2 v) (fSt v) z := by
  obtain ⟨tg, -, -, -, -, wc, wo, -, -, npow, -, -, -, mf, -⟩ := SimpleTraceFormula.div F v 2 D (by norm_num) hdiv cen fin
  obtain ⟨ν, hν, π, hπ⟩ := exNu hdiv cen fin
  obtain ⟨ko, kc⟩ := kerTop fin hν hπ tg wc wo
  have kn : ν.ker.Normal := inferInstance
  have fK : Finite (ν.ker ⧸ ν.ker.subgroupOf ν.ker) := by
    rw [Subgroup.subgroupOf_self]
    have := QuotientGroup.subsingleton_quotient_top (G := ν.ker)
    exact Finite.of_subsingleton
  have fI : Finite (IwahoriCosetSpace₂ v) := Nat.finite_of_card_ne_zero (by rw [card_integralGL_quotient_iwahori]; omega)
  refine ⟨ν.ker, fun a => mem_ker hν, fun z => ?_⟩
  refine ⟨⟨ko, kc, kn⟩, ⟨isOpen_Iw₂, isCompact_Iw₂⟩, hfS le_rfl fK, hf_St, ⟨hfS le_rfl fK, fun a h => ?_⟩,
    ⟨IntegralGLSubgroup v (Fin 2), hfS iwahoriGL2_le_integralGL fI, fun g g' hm ⟨y, hy⟩ => ?_⟩, fun J hJ Jo Jn => ?_, ?_, ?_⟩
  · by_contra c
    exact h (by simp [c])
  · have hg' : g' ∈ ν.ker := by
      have := kn.conj_mem _ hy y
      simpa [mul_assoc] using this
    have d := mf g g' hm
    have nd : ‖g.val.det‖ ^ 2 = unitNormAbs (v := v) g' := by rw [d.2.2.2.1, ← norm_pow, npow]
    rw [(mem_ker hν).1 hg'] at nd
    exact exists_conj_mem_integralGL_of_elliptic d.1 (by nlinarith [norm_nonneg g.val.det])
  · exact orbitSum_indicator_ker_eq_mul_eulerPoincare fin hν hπ npow (fun g g' hm => ⟨(mf g g' hm).1, (mf g g' hm).2.2.2.1⟩) tg kc J hJ Jo Jn
  · refine hC F v (IwahoriGL2 v) (fSt v) isOpen_Iw₂ iwahoriGL2_le_integralGL hf_St ?_
    intro m b ν' hν' t n h01 h10 hn
    obtain rfl : m = fvMeas v := b.measurable_eq
    exact hyp_int ν' h01 h10 hn
  · refine ⟨1, one_ne_zero, fun V _ _ ρ x hx _ => ?_⟩
    rw [hkc_indicator_one_apply_of_fixed _ ρ hx, hkc_indicator_one_apply_of_fixed _ ρ hx, one_smul]
theorem pairSt : OwF → OrbitalVanishingOfConstantTerm → PairSt := fun _ hC F _ _ v n D _ _ _ _ _ _ hdiv cen fin hn => by
  subst hn
  exact exists_normOne_pair_eulerPoincare hC hdiv cen fin
end HilbertGaloisRepresentation
end
end
end
