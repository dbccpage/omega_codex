import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerSteps

open ComplexConjugate Arakelov.Hodge Arakelov.Hodge.Ext Finset
open Complex (I)

noncomputable section
namespace GeneralLinearForms.KahlerHodge.ExteriorInnerProduct
variable {n : ℕ}

theorem realCoordinate_realBasis (i j : RealCoordinateIndex n) : co i (bs j) = if i = j then 1 else 0 := by
  obtain ⟨i, s⟩ := i; obtain ⟨j, t⟩ := j
  by_cases h : i = j
  · subst h; cases s <;> cases t <;> simp [co, bs]
  · cases s <;> cases t <;> simp [co, bs, h]

theorem eq_sum_realBasis (v : E n) : v = ∑ k, ((v k).re • bs (k, false) + (v k).im • bs (k, true)) := by
  ext i
  simp [bs, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]

theorem expand (w : Cov n) : ∑ j, w (bs j) • co j = w := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_rhs => rw [eq_sum_realBasis v]
  simp [Fintype.sum_prod_type, co, mul_comm, add_comm]

theorem sum_ι (w : Cov n) : ∑ j, w (bs j) • ι (co j) = ι w := by
  conv_rhs => rw [← expand w]
  simp

theorem conjCovector_realCoordinate (j : RealCoordinateIndex n) : cj (co j) = co j := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [cj, co]

@[simp] theorem conjCovector_apply (w : Cov n) (v) : cj w v = conj (w v) := rfl

theorem con_apply (w : Cov n) (a) : con w a = ∑ j, w (bs j) • contract (bs j) a := by simp [con]

theorem con_co (j : RealCoordinateIndex n) : con (co j) = contract (bs j) := by simp [con, realCoordinate_realBasis]

theorem contract_anti (u v : E n) (a : Ext (E n)) : contract u (contract v a) = -contract v (contract u a) := by
  induction a with
  | one => simp
  | add a b h k => simp only [map_add, h, k]; abel
  | ι_mul w a h => simp only [contract_ι_mul, map_sub, map_smul, h, mul_neg]; abel

theorem con_contract (w : Cov n) (v) (a) : con w (contract v a) = -contract v (con w a) := by
  simp only [con_apply, map_sum, map_smul, ← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun j _ => by rw [contract_anti]

theorem anti (w w' : Cov n) : con w * con w' = -(con w' * con w) := by
  refine LinearMap.ext fun a => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, con_apply w', map_sum, map_smul, con_contract, smul_neg, Finset.sum_neg_distrib]

theorem car (w w' : Cov n) (a) : con w (ι w' * a) = dot w w' • a - ι w' * con w a := by
  simp [con_apply, dot, smul_sub, Finset.sum_smul, Finset.mul_sum, mul_smul]

theorem pair_long (l : List (E n)) (h : 2 * n < l.length) (a) : pair l a = 0 := by
  rw [← List.ofFn_get l, ← toAlt_apply]
  refine (toAlt _ a).toAlternatingMap.map_linearDependent _ fun i => ?_
  have := i.fintype_card_le_finrank
  simp [Module.finrank_pi_fintype] at this
  omega

theorem sum_succ {κ M : Type} [Fintype κ] [AddCommMonoid M] {r : ℕ} (f : (Fin (r + 1) → κ) → M) :
    ∑ l, f l = ∑ j, ∑ l : Fin r → κ, f (Fin.cons j l) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => κ) _ _ fun _ => rfl).symm

theorem ofFn_cons {κ V : Type} {r : ℕ} (f : κ → V) (j) (l : Fin r → κ) : List.ofFn (f ∘ Fin.cons j l) = f j :: List.ofFn (f ∘ l) := by
  simp [List.ofFn_succ, Function.comp_def]

theorem mono_cons {κ : Type} {r : ℕ} (w : κ → Cov n) (j) (l : Fin r → κ) : mono (w ∘ Fin.cons j l) = ι (w j) * mono (w ∘ l) := by
  simp [mono, List.ofFn_succ]

def ipr (r : ℕ) : Ext (E n) →ₗ⋆[ℂ] Ext (E n) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ _ _ (fun a b => ∑ l : Fin r → RealCoordinateIndex n, conj (pair (.ofFn (bs ∘ l)) a) * pair (.ofFn (bs ∘ l)) b)
    (by simp [add_mul, Finset.sum_add_distrib]) (by simp [Finset.mul_sum, mul_assoc])
    (by simp [mul_add, Finset.sum_add_distrib]) (by simp [Finset.mul_sum, mul_left_comm])

theorem degreeInner_apply (r) (a b : Ext (E n)) : ipr r a b = ∑ l : Fin r → RealCoordinateIndex n, conj (pair (.ofFn (bs ∘ l)) a) * pair (.ofFn (bs ∘ l)) b := rfl

theorem degreeInner_zero (a b : Ext (E n)) : ipr 0 a b = conj (Ext.const a) * Ext.const b := by simp [degreeInner_apply]

theorem degreeInner_succ (r) (a b : Ext (E n)) : ipr (r + 1) a b = ∑ j, ipr r (contract (bs j) a) (contract (bs j) b) := by
  simp only [degreeInner_apply, sum_succ, ofFn_cons, pair_cons]

theorem degreeInner_eq_zero_of_lt {r} (h : 2 * n < r) (a b : Ext (E n)) : ipr r a b = 0 := by
  rw [degreeInner_apply]
  exact Finset.sum_eq_zero fun l _ => by rw [pair_long _ (by simpa) b, mul_zero]

theorem innerDeg_iota_mul (r) (w : Cov n) (a b) : ipr (r + 1) (ι w * a) b = (r + 1) * ipr r a (con (cj w) b) := by
  have e (r a b) : ipr (r + 1) (ι w * a) b = ipr r a (con (cj w) b) - ∑ j, ipr r (ι w * contract (bs j) a) (contract (bs j) b) := by
    simp [degreeInner_succ, con_apply]
  induction r generalizing a b with
  | zero => simp [e, degreeInner_zero]
  | succ r ih =>
    rw [e]
    simp only [ih, con_contract, map_neg, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, ← degreeInner_succ]
    push_cast; ring

def ipL : Ext (E n) →ₗ⋆[ℂ] Ext (E n) →ₗ[ℂ] ℂ := ∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℂ)⁻¹ • ipr r

theorem exteriorInner_eq_sum_degreeInner (a b : Ext (E n)) : ip a b = ∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℂ)⁻¹ * ipr r a b := rfl

theorem exteriorInnerLinear_apply (a b : Ext (E n)) : ipL a b = ip a b := by simp [ipL, exteriorInner_eq_sum_degreeInner, LinearMap.sum_apply]

theorem conj_exteriorInner (a b : Ext (E n)) : conj (ip a b) = ip b a := by simp [ip, mul_comm]

theorem fact_inv (r : ℕ) : ((r + 1).factorial : ℂ)⁻¹ * (r + 1) = (r.factorial : ℂ)⁻¹ := by
  have : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  push_cast [Nat.factorial_succ]; field_simp

theorem adj (w : Cov n) (a b) : ip (ι w * a) b = ip a (con (cj w) b) := by
  have : ip (ι w * a) b = ∑ r ∈ Finset.range (2 * n + 1 + 1), (r.factorial : ℂ)⁻¹ * ipr r (ι w * a) b := by
    rw [Finset.sum_range_succ, degreeInner_eq_zero_of_lt (by omega), exteriorInner_eq_sum_degreeInner]; simp
  rw [this, Finset.sum_range_succ', exteriorInner_eq_sum_degreeInner]
  simp only [innerDeg_iota_mul, ← mul_assoc, fact_inv, degreeInner_zero]; simp

theorem one (a : Ext (E n)) : ip 1 a = Ext.const a := by
  simp [exteriorInner_eq_sum_degreeInner, Finset.sum_range_succ', degreeInner_succ, degreeInner_zero]

def part (r : ℕ) : Module.End ℂ (Ext (E n)) := ∑ l : Fin r → RealCoordinateIndex n, (pair (.ofFn (bs ∘ l))).smulRight (mono (co ∘ l))

theorem part_apply (r) (a : Ext (E n)) : part r a = ∑ l : Fin r → RealCoordinateIndex n, pair (.ofFn (bs ∘ l)) a • mono (co ∘ l) := by
  simp only [part, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem part_zero (a : Ext (E n)) : part 0 a = Ext.const a • 1 := by simp [part_apply, mono]

theorem part_succ (r) (a : Ext (E n)) : part (r + 1) a = ∑ j, ι (co j) * part r (contract (bs j) a) := by
  simp only [part_apply, sum_succ, ofFn_cons, pair_cons, mono_cons, Finset.mul_sum, mul_smul_comm]

theorem part_ι (r) (w : Cov n) (a) : part (r + 1) (ι w * a) = (r + 1 : ℂ) • (ι w * part r a) := by
  have e (r a) : part (r + 1) (ι w * a) = ι w * part r a - ∑ j, ι (co j) * part r (ι w * contract (bs j) a) := by
    rw [part_succ]
    simp only [contract_ι_mul, map_sub, map_smul, mul_sub, Finset.sum_sub_distrib, mul_smul_comm, ← smul_mul_assoc, ← Finset.sum_mul, sum_ι]
  induction r generalizing a with
  | zero => simp [e, part_zero]
  | succ r ih =>
    rw [e]
    simp only [ih, mul_smul_comm, ← mul_assoc, fun j => ι_swap (co j) w]
    simp only [neg_mul, smul_neg, Finset.sum_neg_distrib, ← Finset.smul_sum, mul_assoc, ← Finset.mul_sum, ← part_succ]
    push_cast; module

theorem sum_part (a : Ext (E n)) : ∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℂ)⁻¹ • part r a = a := by
  induction a with
  | one => simp [Finset.sum_range_succ', part_succ, part_zero]
  | add a b h k => simp only [map_add, smul_add, Finset.sum_add_distrib, h, k]
  | ι_mul w a h =>
    have : part (2 * n + 1) (ι w * a) = 0 := by
      rw [part_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [pair_long _ (by simp), zero_smul]
    have e := Finset.sum_range_succ (fun r => (r.factorial : ℂ)⁻¹ • part r (ι w * a)) (2 * n + 1)
    rw [this, smul_zero, add_zero] at e
    rw [← e, Finset.sum_range_succ']
    simp only [part_ι, smul_smul, fact_inv, part_zero, ← mul_smul_comm, ← Finset.mul_sum, h]; simp

theorem eq_zero_of_pair_realBasis_eq_zero (a : Ext (E n)) (h : ∀ r < 2 * n + 1, ∀ l : Fin r → RealCoordinateIndex n, pair (.ofFn (bs ∘ l)) a = 0) : a = 0 := by
  rw [← sum_part a]
  exact Finset.sum_eq_zero fun r m => by simp only [part_apply, h r (Finset.mem_range.1 m), zero_smul, Finset.sum_const_zero, smul_zero]

theorem ext (a : Ext (E n)) (h : ∀ l, pair l a = 0) : a = 0 := eq_zero_of_pair_realBasis_eq_zero a fun _ _ _ => h _

theorem exteriorInner_self_eq_sum_norm_sq (a : Ext (E n)) : ip a a = (∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℝ)⁻¹ * ∑ l : Fin r → RealCoordinateIndex n, ‖pair (.ofFn (bs ∘ l)) a‖ ^ 2 : ℝ) := by
  simp only [ip, Complex.conj_mul']; push_cast; rfl

theorem definite (a : Ext (E n)) (h : ip a a = 0) : a = 0 := by
  rw [exteriorInner_self_eq_sum_norm_sq, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
  refine eq_zero_of_pair_realBasis_eq_zero a fun r m l => ?_
  have := (mul_eq_zero.1 (h r (Finset.mem_range.2 m))).resolve_left (by positivity)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at this
  simpa using this l (Finset.mem_univ _)

theorem tight {κ : Type} [Fintype κ] (w : κ → Cov n) (h : Tight w) (r) (a b) :
    ipr r a b = ∑ l : Fin r → κ, ip a (mono (w ∘ l)) * ip (mono (w ∘ l)) b := by
  induction r generalizing a b with
  | zero => simp [mono, degreeInner_zero, one, ← conj_exteriorInner 1 a]
  | succ r ih =>
    simp only [sum_succ, mono_cons, ← fun x => conj_exteriorInner x a, adj]
    simp only [conj_exteriorInner, ← ih, degreeInner_succ, con_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, conjCovector_apply, smul_eq_mul,
      RingHom.id_apply, Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, h j]
    simp

end GeneralLinearForms.KahlerHodge.ExteriorInnerProduct

theorem GeneralLinearForms.KahlerHodge.exteriorInnerProductProperties_holds (n : ℕ) : GeneralLinearForms.KahlerHodge.ExteriorInnerProductProperties n where
  definite := ExteriorInnerProduct.definite
  ext := ExteriorInnerProduct.ext
  one := ExteriorInnerProduct.one
  adj := ExteriorInnerProduct.adj
  car := ExteriorInnerProduct.car
  anti := ExteriorInnerProduct.anti
  tight w h a b := (ExteriorInnerProduct.exteriorInner_eq_sum_degreeInner a b).trans (Finset.sum_congr rfl fun r _ => by rw [ExteriorInnerProduct.tight w h])
