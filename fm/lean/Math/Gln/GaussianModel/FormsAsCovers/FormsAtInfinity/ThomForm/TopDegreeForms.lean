import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Diagonal

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset
open Capelli (leafForms)
open scoped ComplexConjugate

variable {n : ℕ} {x : Point n} (e e' : Bool) (u v : Fin n → ℂ) {w : ExteriorFockSpace (Idx n)}

def ext₁ : Module.End ℂ (ExteriorFockSpace (Idx n)) := ∑ i, u i • (wedge (idx e (.inl i))).toLinearMap

def int₁ : Module.End ℂ (ExteriorFockSpace (Idx n)) := ∑ i, u i • (contract (idx e (.inl i))).toLinearMap

theorem ext_ext (w) : ext₁ e u (ext₁ e' v w) = -ext₁ e' v (ext₁ e u w) := by
  simp only [ext₁, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_sum, ← sum_neg_distrib, ContinuousLinearMap.coe_coe]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [ExteriorFockSpace.wedge_wedge]; module

theorem contract_ext (i w) : contract (idx e (.inl i)) (ext₁ e' v w) = (if e = e' then v i else 0) • w - ext₁ e' v (contract (idx e (.inl i)) w) := by
  by_cases h : e = e' <;> simp [ext₁, eq_sub_of_add_eq (ExteriorFockSpace.contract_wedge _ _ w), smul_sub, h]

theorem int_ext (w) : int₁ e u (ext₁ e' v w) = (if e = e' then u ⬝ᵥ v else 0) • w - ext₁ e' v (int₁ e u w) := by
  by_cases h : e = e' <;> simp [int₁, contract_ext, smul_sub, h, dotProduct, sum_smul, mul_smul]

def dpIndices (n : ℕ) : Finset (Idx n) := {a | isA a = 0}

def wedgeDelLogNormSq (x : Point n) : Module.End ℂ (ExteriorFockSpace (Idx n)) := ext₁ e fun i => tw e (dualP i x)

def radialContraction (x : Point n) : Module.End ℂ (ExteriorFockSpace (Idx n)) := int₁ e fun i => tw e (x.2.1 i)

structure IsTop (X : Forms n) : Prop where
  leaf : X ∈ leafForms n (2 * (n - 1))
  pure : dil 0 X = X

variable {X : Forms n}

theorem radialContraction_eq_zero {d} (l : X ∈ leafForms n d) (p : dil 0 X = X) : radialContraction e x (X x) = 0 := by
  have this (k) : contract (idx e (.inr k)) (X x) = 0 := by
    rw [← p]; ext s; by_cases m : idx e (.inr k) ∈ s <;> simp [ExteriorFockSpace.contract_apply, dil_apply, stretch_apply, m]
  simpa [Norm.radial, this, radialContraction, int₁, euler] using (IsDifferentialOfDegree.id.hor l).radial x e

def topAt (x : Point n) (w : ExteriorFockSpace (Idx n)) : ℂ := wedgeDelLogNormSq false x (wedgeDelLogNormSq true x w) (dpIndices n)

theorem IsTop.eq [NeZero n] (h : IsTop X) (hx : x ∈ dom n) : X x = topAt x (X x) • radialContraction true x (radialContraction false x (Pi.single (dpIndices n) 1)) := by
  have s {k w} (e u) (h : ∀ s, w s ≠ 0 → s ⊆ dpIndices n ∧ #s = k) (s) (z : ext₁ e u w s ≠ 0) : s ⊆ dpIndices n ∧ #s = k + 1 := by
    simp only [ext₁, LinearMap.sum_apply, Finset.sum_apply] at z
    obtain ⟨i, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
    obtain ⟨m, z⟩ := ite_ne_right_iff.1 ((ExteriorFockSpace.wedge_apply ..).symm.trans_ne (right_ne_zero_of_mul z))
    replace z := right_ne_zero_of_mul z
    exact ⟨insert_erase m ▸ insert_subset (by simp [dpIndices]) (h _ z).1, by rw [← (h _ z).2, card_erase_add_one m]⟩
  have c : #(dpIndices n) = 2 * (n - 1) + 1 + 1 := by have := NeZero.ne n; rw [dpIndices, card_filter]; simp only [Fintype.sum_sum_type]; simp [isA]; omega
  have : wedgeDelLogNormSq false x (wedgeDelLogNormSq true x (X x)) = topAt x (X x) • Pi.single (dpIndices n) 1 := funext fun t => by
    rcases eq_or_ne t (dpIndices n) with rfl | d; · simp [topAt]
    refine .trans (by_contra fun z => d ?_) (by simp [d] : (0 : ℂ) = _)
    obtain ⟨a, b⟩ := s _ _ (s _ _ fun s z => ⟨by
      rw [← h.pure, dil_apply, stretch_apply] at z; simpa [dpIndices, subset_iff, and_assoc] using left_ne_zero_of_mul z, not_imp_comm.1 (h.leaf.2 x s) z⟩) t z
    exact eq_of_subset_of_card_le a (by omega)
  have k (e) : (fun i => tw e (x.2.1 i)) ⬝ᵥ (fun i => tw e (dualP i x)) = 1 := by simpa [dotProduct, mul_comm] using congrArg (tw e) (sum_dualP_mul_eq_one hx.1)
  have z (e) := radialContraction_eq_zero (x := x) e h.leaf h.pure
  simp only [← map_smul, ← this]
  simp only [radialContraction] at z; simp [radialContraction, wedgeDelLogNormSq, int_ext, k, z, -tw_true, -tw_false]

theorem IsTop.ext [NeZero n] (h : IsTop X) (hx : x ∈ dom n) (z : (fun i => tw e (x.2.1 i)) ⬝ᵥ u = 0) : ext₁ e u (X x) = 0 := by
  have a (e' w) : ext₁ e u (radialContraction e' x w) = -radialContraction e' x (ext₁ e u w) := by by_cases h : e' = e <;> simp [radialContraction, int_ext, h, z]
  have b (i) : wedge (idx e (.inl i)) (Pi.single (dpIndices n) 1) = 0 := funext fun s => by
    simp [ExteriorFockSpace.wedge_apply, Pi.single_apply, (ne_of_mem_of_not_mem' (by simp [dpIndices]) (notMem_erase (idx e (.inl i)) s) : dpIndices n ≠ _).symm]
  rw [h.eq hx, map_smul, a, a]; simp [ext₁, b]

theorem contact_apply (u : Fin n → Coef n) (W : Forms n) : contact e u W x = ext₁ e (fun i => tw e (u i x)) (W x) := by
  simp [contact_eq, wedgeOp_apply, ext₁]

theorem differential_sq_p : dm e (sqC pC : Coef n) = mul (sqC pC) * contact e dualP := by
  rw [isHol_graph_coefficient.dm_sqC, contact, mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc, ← map_mul]; congr 1; exact mul_congr fun x hx => by cases e <;> simp [dualP_apply, sqC_apply, (len_pos hx.1).ne']

theorem differential_reciprocalLengthCoef_sq : dm e (reciprocalLengthCoef ^ 2 : Coef n) = -(mul (reciprocalLengthCoef ^ 2) * contact e dualP) := by
  rw [differential_comp₂ e (l := reciprocalLengthCoef ^ 2) (d := -(reciprocalLengthCoef ^ 2) ^ 2) (F := (·⁻¹)) (F' := fun t => -(t ^ 2)⁻¹) (sqC_apply pC) (by simp) (by simp)
    fun _ hx => hasDerivAt_inv (pow_pos (len_pos hx.1) 2).ne', differential_sq_p, ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
  congr 1; exact mul_congr fun x hx => by simp [sqC_apply]; field_simp

theorem fubiniStudyForm_eq : fubiniStudyForm = ac (del false) (contact true dualP : FormOperator n) := by
  rw [fubiniStudyForm, ddc_mul_eq_anticommutator, differential_comp₂ true (l := logNormSqCoef) (d := reciprocalLengthCoef ^ 2) (F := Real.log) (F' := (·⁻¹)) (sqC_apply pC) (fun _ => rfl) (by simp)
    fun _ hx => Real.hasDerivAt_log (pow_pos (len_pos hx.1) 2).ne', differential_sq_p, ← mul_assoc, ← map_mul,
    mul_congr (k := 1) fun x hx => by simp [sqC_apply, (len_pos hx.1).ne'], map_one, one_mul]

theorem fubiniStudyForm_apply (hx : x ∈ dom n) (W : Forms n) : fubiniStudyForm W x =
    (len x.2.1 : ℂ)⁻¹ ^ 2 • ∑ i, wedge (idx false (.inl i)) (wedge (idx true (.inl i)) (W x)) - wedgeDelLogNormSq false x (wedgeDelLogNormSq true x (W x)) := by
  have z : (len x.2.1 : ℂ) ≠ 0 := by exact_mod_cast (len_pos hx.1).ne'
  have p (e) (j : Fin n) : dm e ((pC j).bar e) = cliff (wedge (idx e (.inl j))) := FormOperator.ext fun W x hx => by
    simp [dm_eq_sum, Coef.der_apply, wirtinger_bar, wirtinger_pC_dir _ hx]; simp [dir, Pi.single_apply]
  have := congrArg (· W x) (isHol_graph_coefficient (n := n)).ddc_mul_sqC
  simp only [ddc_mul_eq_anticommutator, differential_sq_p, ac_times, ← fubiniStudyForm_eq, p, LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply, cliff_apply] at this
  simp only [← this, LinearMap.add_apply, Forms.add_apply, Module.End.mul_apply, mul_apply, contact_apply, sqC_apply, wedgeDelLogNormSq, pCoord_apply]
  match_scalars <;> simp [z]

def etaPow (n k : ℕ) : Forms n := (fubiniStudyForm ^ k : FormOperator n) oneForm

theorem etaPow_succ (k) : etaPow n (k + 1) = fubiniStudyForm (etaPow n k) := by simp [etaPow, pow_succ']

theorem etaPow_good (k : ℕ) : fubiniStudyForm ^ k ∈ good n (k, k) := by
  induction k with
  | zero => exact good_one
  | succ k i => rw [pow_succ]; exact good_mul i eta_good

theorem etaPow_leaf (k) : etaPow n k ∈ leafForms n (2 * k) := good_leaf (etaPow_good k) _

theorem del_etaPow (k) : del e (etaPow n k) = 0 :=
  (LinearMap.congr_fun ((commute_del_ddc e (mul logNormSqCoef)).pow_right k) oneForm).trans (by simp [oneForm, (isFlat_toForm _).del])

theorem dil_etaPow (t k) : dil t (etaPow n k) = etaPow n k := by
  induction k with
  | zero => exact (isFlat_toForm _).dil t
  | succ k i =>
    refine Forms.ext fun x hx => ?_
    rw [etaPow_succ, dil_apply, fubiniStudyForm_apply hx, fubiniStudyForm_apply (x := zoom t x) hx]
    simp [wedgeDelLogNormSq, ext₁, stretch_wedge, ← dil_apply, i]

theorem isTop_etaPow : IsTop (etaPow n (n - 1)) := ⟨etaPow_leaf _, dil_etaPow ..⟩

def lowerP : Module.End ℂ (ExteriorFockSpace (Idx n)) := ∑ i, (contract (idx true (.inl i))).toLinearMap * (contract (idx false (.inl i))).toLinearMap

theorem lower_ext (w) : lowerP (ext₁ false u (ext₁ true v w)) =
    (u ⬝ᵥ v) • w - ext₁ true v (int₁ true u w) - ext₁ false u (int₁ false v w) + ext₁ false u (ext₁ true v (lowerP w)) := by
  simp [lowerP, contract_ext, int₁, smul_sub, dotProduct, sum_smul, mul_smul, sum_add_distrib]; abel

theorem lower_etaPow (hx : x ∈ dom n) (k : ℕ) : lowerP (etaPow n (k + 1) x) = ((k + 1) * (n - 1 - k) * (len x.2.1 : ℂ)⁻¹ ^ 2) • etaPow n k x := by
  have s (e) (i : Fin n) (w) : wedge (idx e (.inl i)) w = ext₁ e (Pi.single i 1) w := by simp [ext₁, Pi.single_apply]
  have t (e) (i : Fin n) (w) : int₁ e (Pi.single i 1) w = contract (idx e (.inl i)) w := by simp [int₁, Pi.single_apply]
  let N (e) : Module.End ℂ (ExteriorFockSpace (Idx n)) := ∑ i, ext₁ e (Pi.single i 1) * (contract (idx e (.inl i))).toLinearMap
  have a (e e' u w) : N e (ext₁ e' u w) = (if e = e' then ext₁ e' u w else 0) + ext₁ e' u (N e w) := by
    have : ∑ i, u i • ext₁ e' (Pi.single i 1) w = ext₁ e' u w := by simp [← s]; simp [ext₁]
    by_cases h : e = e' <;> simp [N, contract_ext, ext_ext _ e' (Pi.single _ 1) u, h, sum_add_distrib, this]
  have b (e) (k : ℕ) : N e (etaPow n k x) = (k : ℂ) • etaPow n k x := by
    induction k with
    | zero => simp [N, etaPow, oneForm_apply hx]
    | succ k i => cases e <;> simp [etaPow_succ, fubiniStudyForm_apply hx, s, wedgeDelLogNormSq, a, i, sum_add_distrib, ← smul_sum] <;> module
  have z (e k) : int₁ e (fun i => tw (!e) (dualP i x)) (etaPow n k x) = 0 := by
    have := congrArg ((len x.2.1 : ℂ)⁻¹ ^ 2 • ·) (radialContraction_eq_zero (x := x) e (etaPow_leaf k) (dil_etaPow 0 k))
    cases e <;> simpa [radialContraction, int₁, dualP_apply, smul_sum, mul_smul, -smul_eq_zero] using this
  have q : (fun i => tw false (dualP i x)) ⬝ᵥ (fun i => tw true (dualP i x)) = (len x.2.1 : ℂ)⁻¹ ^ 2 := by
    rw [← mul_one (_ ^ 2), ← sum_dualP_mul_eq_one hx.1, mul_sum]; exact sum_congr rfl fun i _ => by simp [dualP_apply]; ring
  have c (k : ℕ) : lowerP (etaPow n (k + 1) x) =
      ((n - 1 - 2 * k) * (len x.2.1 : ℂ)⁻¹ ^ 2) • etaPow n k x + fubiniStudyForm (cliff (LinearMap.toContinuousLinearMap lowerP) (etaPow n k)) x := by
    have z₀ := z false k; have z₁ := z true k
    simp only [N, LinearMap.sum_apply, Module.End.mul_apply, ContinuousLinearMap.coe_coe, Bool.not_false, Bool.not_true] at b z₀ z₁
    simp only [etaPow_succ, fubiniStudyForm_apply hx, s, wedgeDelLogNormSq, map_sub, map_smul, map_sum, lower_ext, z₀, z₁, q, t, sum_add_distrib, sum_sub_distrib, b]
    simp [-nsmul_eq_mul]; module
  have d {k} {z : ℂ} {W : Forms n} (h : W x = z • etaPow n k x) : fubiniStudyForm W x = z • etaPow n (k + 1) x := by
    simp only [etaPow_succ, fubiniStudyForm_apply hx, h, map_smul, ← smul_sum]; module
  induction k with
  | zero => rw [c, d (k := 0) (z := 0) (by simp [lowerP, etaPow, oneForm_apply hx])]; simp
  | succ k i => rw [c, d i]; push_cast; module

theorem etaPow_ne (hx : x ∈ dom n) {k} (l : k < n) : etaPow n k x ≠ 0 := by
  induction k with
  | zero => exact fun h => by simpa [etaPow, oneForm_apply hx, exteriorUnit] using congrFun h ∅
  | succ k i =>
    have : (n - 1 - k : ℂ) ≠ 0 := by rw [sub_sub, sub_ne_zero]; norm_cast; omega
    exact fun h => by simpa [h, this, (len_pos hx.1).ne', i (by omega), Nat.cast_add_one_ne_zero] using (lower_etaPow hx k).symm

theorem ext_etaPow {m : ℕ} {x : Point (m + 2)} (hx : x ∈ dom _) {u v} (a : (fun i => tw false (x.2.1 i)) ⬝ᵥ u = 0)
    (b : (fun i => tw true (x.2.1 i)) ⬝ᵥ v = 0) :
    ((m + 1) * (len x.2.1 : ℂ)⁻¹ ^ 2) • ext₁ false u (ext₁ true v (etaPow _ m x)) = (u ⬝ᵥ v) • etaPow _ (m + 1) x := by
  have p : ext₁ false u (etaPow _ (m + 1) x) = 0 := isTop_etaPow.ext _ _ hx a
  have q : ext₁ true v (etaPow _ (m + 1) x) = 0 := isTop_etaPow.ext _ _ hx b
  have r := lower_ext u v (etaPow _ (m + 1) x)
  have s := int_ext false false v u (etaPow _ (m + 1) x)
  have t := int_ext true true u v (etaPow _ (m + 1) x)
  simp only [p, q, map_zero, lower_etaPow hx, map_smul, ite_true, dotProduct_comm v] at r s t
  push_cast at r
  linear_combination (norm := module) s + t - r

def linearCoef : Coef n := ∑ i, v i • pC i

def zonal : Coef n := (linearCoef v).bar false * (linearCoef v).bar true * reciprocalLengthCoef ^ 2

theorem linearCoef_apply : linearCoef v x = v ⬝ᵥ x.2.1 := by simp [linearCoef, dotProduct]

theorem differential_linC_bar : dm e ((linearCoef v).bar e') = if e = e' then contact e fun i => algebraMap ℂ _ (v i) else 0 := FormOperator.ext fun W x hx => by
  have h (e a) := wirtinger_of_affine_on_line (v := dir a) (u := v ⬝ᵥ (dir a).2.1) ((linearCoef v).smooth.diff hx) (by simp [linearCoef_apply]) e
  by_cases z : e = e' <;> simp [dm_eq_sum, Coef.der_apply, wirtinger_bar, h, z]
  simp [contact_apply, ext₁, dir]

theorem differential_coef_pow (h : Coef n) (d : ℕ) : dm e (h ^ (d + 1)) = (d + 1 : ℂ) • (mul (h ^ d) * dm e h) := by
  induction d with
  | zero => simp
  | succ d i => rw [pow_succ, wedgeDifferential_mul, i, mul_smul_comm, ← mul_assoc, ← map_mul, ← pow_succ']; push_cast; module

theorem ddc_zonal_pow {m : ℕ} {x : Point (m + 2)} (hx : x ∈ dom _) {v} (o : v ⬝ᵥ star v = 1) (d : ℕ) :
    (m + 1 : ℂ) • del false (del true (mul (zonal v ^ (d + 1)) (etaPow _ m))) x =
      ((d + 1) * ((d + 1) * zonal v x ^ d - (d + m + 2) * zonal v x ^ (d + 1))) • etaPow _ (m + 1) x := by
  have l (e h) (W : Forms (m + 2)) : del e (mul h W) = dm e h W + mul h (del e W) := by simp [dm]
  let A (e) : FormOperator (m + 2) := contact e fun i => algebraMap ℂ _ (v i)
  have a : ac (del false) (A true) = 0 := by have := ac_del_dm false true ((linearCoef v).bar true); simpa [differential_linC_bar, ac] using this
  obtain ⟨h, p, q⟩ : ∃ h, dm false (zonal v ^ d) = mul h * dm false (zonal v) ∧ h x * zonal v x = d * zonal v x ^ d := by
    obtain _ | d := d
    exacts [⟨0, by simp [dm]⟩, ⟨(d + 1 : ℂ) • zonal v ^ d, by simp [differential_coef_pow], by simp [pow_succ, mul_assoc]⟩]
  let u (e) (i) := tw e (v i - linearCoef v x * dualP i x)
  have k (e) : (fun i => tw e (x.2.1 i)) ⬝ᵥ u e = 0 := by
    simp only [u, dotProduct, ← map_mul, ← map_sum, mul_comm (x.2.1 _), sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, sum_dualP_mul_eq_one hx.1, linearCoef_apply]; simp
  have t := ext_etaPow hx (k false) (k true)
  have c : u false ⬝ᵥ u true = 1 - zonal v x := by
    have : u true = star v - (conj (linearCoef v x) * (len x.2.1 : ℂ)⁻¹ ^ 2) • x.2.1 := by ext; simp [u, dualP_apply]; ring
    rw [this, dotProduct_sub, dotProduct_smul, dotProduct_comm _ x.2.1, show x.2.1 ⬝ᵥ _ = _ from k false, ← o]
    simp [u, dotProduct, sub_mul, zonal, dualP_apply, mul_assoc, ← mul_sum]; left
    simp [linearCoef, mul_comm]
  have s (e w) : ext₁ e (u e) w = ext₁ e (fun i => tw e (v i)) w - tw e (linearCoef v x) • ext₁ e (fun i => tw e (dualP i x)) w := by
    simp [ext₁, u, sub_smul, smul_sum, mul_smul]
  have z (e) : dm e (zonal v) = mul (reciprocalLengthCoef ^ 2) * (mul ((linearCoef v).bar !e) * A e) - mul (zonal v) * contact e dualP := FormOperator.ext fun W x _ => by
    cases e <;> simp only [zonal, wedgeDifferential_mul, differential_reciprocalLengthCoef_sq, differential_linC_bar] <;> simp [A, -map_pow, -map_mul] <;> module
  have y : zonal v x = tw false (linearCoef v x) * tw true (linearCoef v x) * (len x.2.1 : ℂ)⁻¹ ^ 2 := by simp [zonal]
  simp only [l, del_etaPow, map_zero, add_zero, differential_coef_pow _ (zonal v), z, p, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, map_smul, map_sub,
    map_add, map_neg, differential_reciprocalLengthCoef_sq, differential_linC_bar, ac_apply a, ac_apply fubiniStudyForm_eq.symm, ← etaPow_succ, Bool.not_true, Bool.not_false, ite_true, LinearMap.neg_apply,
    LinearMap.zero_apply, sub_zero]
  simp only [A, Forms.smul_apply, Forms.add_apply, Forms.sub_apply, Forms.neg_apply, mul_apply, contact_apply, Coef.pow_apply, Coef.bar_apply,
    Coef.algebraMap_apply, reciprocalLengthCoef_apply, map_smul]
  simp only [s, c, map_sub, map_smul] at t
  rw [pow_succ (zonal v x)]
  generalize zonal v x ^ d = Z at q ⊢
  rw [y] at q t ⊢
  linear_combination (norm := module) ((d + 1) * (Z + h x * (tw false (linearCoef v x) * tw true (linearCoef v x) * (len x.2.1 : ℂ)⁻¹ ^ 2))) • t +
    ((d + 1) * (1 - tw false (linearCoef v x) * tw true (linearCoef v x) * (len x.2.1 : ℂ)⁻¹ ^ 2)) • q • etaPow _ (m + 1) x

end FormsAsCovers.Infinity.Thom
