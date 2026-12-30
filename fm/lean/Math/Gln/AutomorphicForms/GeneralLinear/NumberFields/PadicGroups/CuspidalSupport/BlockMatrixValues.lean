import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SymmetricFunctions (Uni sup dg)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs


section ring
variable {R : Type} [CommRing R] {n m m' m₁ m₂ i k i' k' l : ℕ}

variable (R) in
def inc (n i m : ℕ) : Matrix (Fin n) (Fin m) R := of fun a b => if a.val = i + b.val then 1 else 0
theorem inc_mul_apply (x : Matrix (Fin m) (Fin l) R) (a b) : (inc R n i m * x) a b = if h : i ≤ a.val ∧ a.val - i < m then x ⟨_, h.2⟩ b else 0 := by
  simp only [mul_apply, inc, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h.2⟩ (fun c _ e => ite_eq_right fun e' => e (Fin.ext (by simp; omega))) (by simp), ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun c _ => ite_eq_right (by omega)
theorem mul_inc_apply (h : i + m ≤ n) (x : Matrix (Fin l) (Fin n) R) (a b) : (x * inc R n i m) a b = x a ⟨i + b, by omega⟩ := by
  simp only [mul_apply, inc, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨i + b, by omega⟩ (fun c _ e => ite_eq_right fun e' => e (Fin.ext e')) (by simp), ite_eq_left rfl]
theorem transpose_inclusion_mul_apply (h : i + m ≤ n) (x : Matrix (Fin n) (Fin l) R) (a b) : ((inc R n i m)ᵀ * x) a b = x ⟨i + a, by omega⟩ b := by
  rw [← transpose_apply (_ * x), transpose_mul, transpose_transpose, mul_inc_apply h, transpose_apply]
theorem transpose_inclusion_mul_self (h : i + m ≤ n) : (inc R n i m)ᵀ * inc R n i m = 1 := Matrix.ext fun a b => by rw [mul_inc_apply h]; simp [inc, one_apply, Fin.ext_iff, eq_comm]
theorem transpose_inclusion_mul_of_disjoint (h : i + m ≤ k ∨ k + m' ≤ i) : (inc R n i m)ᵀ * inc R n k m' = 0 := Matrix.ext fun a b => mul_apply.trans <| Finset.sum_eq_zero fun c _ => by
  simp only [inc, transpose_apply, of_apply]; split_ifs <;> first | omega | simp
theorem inc_inc (h : k + m' ≤ m) : inc R n i m * inc R m k m' = inc R n (i + k) m' := Matrix.ext fun a b => by rw [mul_inc_apply h]; simp [inc, add_assoc]

def pad (n i k : ℕ) (x : Matrix (Fin m₁) (Fin m₂) R) : Matrix (Fin n) (Fin n) R := inc R n i m₁ * x * (inc R n k m₂)ᵀ
theorem pad_apply (x : Matrix (Fin m₁) (Fin m₂) R) (a b) :
    pad n i k x a b = if h : (i ≤ a.val ∧ k ≤ b.val) ∧ a.val - i < m₁ ∧ b.val - k < m₂ then x ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else 0 := by
  rw [pad, ← transpose_apply (_ * _ᵀ), transpose_mul, transpose_transpose, inc_mul_apply]
  simp only [transpose_apply, inc_mul_apply]
  split_ifs <;> first | omega | rfl
theorem pad_add (x y : Matrix (Fin m₁) (Fin m₂) R) : pad n i k (x + y) = pad n i k x + pad n i k y := by simp only [pad, Matrix.mul_add, Matrix.add_mul]
theorem pad_sub (x y : Matrix (Fin m₁) (Fin m₂) R) : pad n i k (x - y) = pad n i k x - pad n i k y := by simp only [pad, Matrix.mul_sub, Matrix.sub_mul]
theorem pad_neg (x : Matrix (Fin m₁) (Fin m₂) R) : pad n i k (-x) = -pad n i k x := by simp only [pad, Matrix.mul_neg, Matrix.neg_mul]
theorem pad_smul (c : R) (x : Matrix (Fin m₁) (Fin m₂) R) : pad n i k (c • x) = c • pad n i k x := by simp only [pad, Matrix.mul_smul, Matrix.smul_mul]
theorem pad_zero : pad n i k (0 : Matrix (Fin m₁) (Fin m₂) R) = 0 := by simp [pad]
theorem pad_self (x : Matrix (Fin n) (Fin n) R) : pad n 0 0 x = x := Matrix.ext fun a b => by simp [pad_apply]
theorem pad_mul (h : k + m₂ ≤ n) (x : Matrix (Fin m₁) (Fin m₂) R) (y : Matrix (Fin m₂) (Fin m) R) : pad n i k x * pad n k l y = pad n i l (x * y) := by
  simp only [pad, Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ᵀ, transpose_inclusion_mul_self h, Matrix.one_mul]
theorem pad_mul_apart (h : k + m₂ ≤ i' ∨ i' + m ≤ k) (x : Matrix (Fin m₁) (Fin m₂) R) (y : Matrix (Fin m) (Fin m') R) : pad n i k x * pad n i' k' y = 0 := by
  simp only [pad, Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ᵀ, transpose_inclusion_mul_of_disjoint h]; simp
theorem pad_pad (h : i' + m₁ ≤ m) (h' : k' + m₂ ≤ m) (x : Matrix (Fin m₁) (Fin m₂) R) : pad n i k (pad m i' k' x) = pad n (i + i') (k + k') x := by
  simp only [pad, ← inc_inc (n := n) h, ← inc_inc (n := n) h', transpose_mul, Matrix.mul_assoc]
end ring

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' m₁ m₂ i k i' k' l : ℕ} {t : kv v}

theorem toGL_val {x : Matrix (Fin n) (Fin n) (kv v)} (h : IsUnit x) : (toGL x).val = x := by simp [toGL, h]
theorem toGL_coe (g : GLv v n) : toGL g.val = g := Units.ext (toGL_val g.isUnit)
theorem norm_pad_le {x : Matrix (Fin m₁) (Fin m₂) (kv v)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ a b, ‖x a b‖ ≤ r) (a b) : ‖pad n i k x a b‖ ≤ r := by
  rw [pad_apply]; split_ifs; exacts [h _ _, by simpa]
theorem norm_entry (x : Fin m₁ → Fin m₂ → kv v) (a b) : ‖x a b‖ ≤ ‖x‖ := (norm_le_pi_norm _ _).trans (norm_le_pi_norm x _)

section put
variable (h : i + m₁ ≤ k ∨ k + m₂ ≤ i) (x y : Fin m₁ → Fin m₂ → kv v)
include h
theorem elementaryBlock_val : (put n i k x).val = 1 + pad n i k (of x) := by
  rw [put, ← toGL_val (x := 1 + pad n i k (of x)) (IsUnit.of_mul_eq_one (1 - pad n i k (of x)) (by simp [mul_sub, add_mul, pad_mul_apart h.symm]))]
  congr 2; refine Matrix.ext fun a b => ?_
  simp only [of_apply, Matrix.add_apply, pad_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem offDiagBlock_apply (a b) : (put n i k x).val a b =
    if h : (i ≤ a.val ∧ k ≤ b.val) ∧ a.val - i < m₁ ∧ b.val - k < m₂ then x ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else if a = b then 1 else 0 := by
  simp only [elementaryBlock_val h, of_apply, Matrix.add_apply, pad_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem elementaryBlock_add : put n i k (x + y) = put n i k x * put n i k y := Units.ext (by
  simp only [Units.val_mul, elementaryBlock_val h, mul_add, add_mul, pad_mul_apart h.symm, ← of_add_of, pad_add, mul_one, one_mul]; abel)
theorem elementaryBlock_zero : put n i k (0 : Fin m₁ → Fin m₂ → kv v) = 1 := by simpa using elementaryBlock_add (n := n) h (0 : Fin m₁ → Fin m₂ → kv v) 0
theorem elementaryBlock_neg : put n i k (-x) = (put n i k x)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← elementaryBlock_add h, neg_add_cancel, elementaryBlock_zero h])
theorem det_elementaryBlock : (put n i k x).val.det = 1 := by rw [elementaryBlock_val h, pad, det_one_add_mul_comm, ← Matrix.mul_assoc, transpose_inclusion_mul_of_disjoint h.symm]; simp
theorem elementaryBlock_mem_Kl (ht : ‖t‖ < 1) {x : Fin m₁ → Fin m₂ → kv v} (hx : ‖x‖ ≤ ‖t‖) : put n i k x ∈ PrincipalCongruenceSubgroup₉ v n t := (mem_Kl ht).2 fun a b => by
  rw [elementaryBlock_val h, add_sub_cancel_left]; exact norm_pad_le (norm_nonneg _) (fun a b => (norm_entry x a b).trans hx) a b
theorem norm_elementaryBlock_le (a b) : ‖(put n i k x).val a b‖ ≤ max 1 ‖x‖ := by
  rw [offDiagBlock_apply h]; split_ifs <;> simp [norm_entry]
theorem elementaryBlock_mem_KO {x : Fin m₁ → Fin m₂ → kv v} (hx : ‖x‖ ≤ 1) : put n i k x ∈ KO v n := mem_integralGL_iff_norm_det_eq_one.2 ⟨fun a b => (norm_elementaryBlock_le h x a b).trans (by simpa), by simp [det_elementaryBlock h]⟩
theorem continuous_offDiagBlock : Continuous (put n i k : (Fin m₁ → Fin m₂ → kv v) → GLv v n) := by
  have : Continuous fun x : Fin m₁ → Fin m₂ → kv v => (put n i k x).val := by
    simp only [elementaryBlock_val h, pad]; exact continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  exact Units.continuous_iff.2 ⟨this, by simp only [← elementaryBlock_neg h]; exact this.comp continuous_neg⟩
theorem offDiagBlock_comm (h' : i' + m ≤ k' ∨ k' + m' ≤ i') (e : k + m₂ ≤ i' ∨ i' + m ≤ k) (e' : k' + m' ≤ i ∨ i + m₁ ≤ k') (z : Fin m → Fin m' → kv v) :
    put n i k x * put n i' k' z = put n i' k' z * put n i k x := Units.ext (by
  simp only [Units.val_mul, elementaryBlock_val h, elementaryBlock_val h', mul_add, add_mul, pad_mul_apart e, pad_mul_apart e', mul_one, one_mul]; abel)
theorem elementaryBlock_commutator (h' : k + m₂ ≤ l ∨ l + m ≤ k) (e : i + m₁ ≤ l ∨ l + m ≤ i) (le : k + m₂ ≤ n) (z : Fin m₂ → Fin m → kv v) :
    put n k l z * put n i k x = put n i k x * put n i l (-of.symm (of x * of z)) * put n k l z := Units.ext (by
  simp only [Units.val_mul, elementaryBlock_val h, elementaryBlock_val h', elementaryBlock_val e, mul_add, add_mul, pad_mul_apart e.symm, pad_mul_apart h.symm, pad_mul_apart h'.symm, pad_mul le, mul_one, one_mul,
    ← neg_of, Equiv.apply_symm_apply, zero_mul]
  rw [pad_neg]; abel)
end put
theorem uni_elementaryBlock (h : i + m₁ ≤ k) (x : Fin m₁ → Fin m₂ → kv v) : Uni (put n i k x) := fun a b c => by rw [offDiagBlock_apply (.inl h), dite_eq_right (by omega)]
theorem sup_elementaryBlock_eq_zero (h : i + m₁ < k) (x : Fin m₁ → Fin m₂ → kv v) : sup 0 (put n i k x) = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
  rw [offDiagBlock_apply (.inl h.le)]; split_ifs <;> first | omega | rfl
theorem sup_elementaryBlock_row (h : i + 1 < n) (x : Fin 1 → Fin (m + 1) → kv v) : sup 0 (put n i (i + 1) x) = x 0 0 := by
  rw [sup, Finset.sum_eq_single ⟨i, by omega⟩ _ (by simp), Finset.sum_eq_single ⟨i + 1, h⟩ (fun b _ e => ite_eq_right fun e' => e (Fin.ext e'.2.symm)) (by simp)]
  · simp [offDiagBlock_apply (.inl le_rfl)]
  · refine fun a _ e => Finset.sum_eq_zero fun b _ => ?_
    have : a.val ≠ i := fun e' => e (Fin.ext e')
    rw [offDiagBlock_apply (.inl le_rfl)]; split_ifs <;> first | omega | rfl
theorem elementaryBlock_append_rows (h : i + (m + m') ≤ k ∨ k + m₂ ≤ i) (x : Fin m → Fin m₂ → kv v) (y : Fin m' → Fin m₂ → kv v) : put n i k (Fin.append x y) = put n i k x * put n (i + m) k y := Units.ext (by
  rw [Units.val_mul, elementaryBlock_val h, elementaryBlock_val (by omega), elementaryBlock_val (by omega), mul_add, mul_one, add_mul, pad_mul_apart (by omega), one_mul, add_zero, add_assoc]
  congr 1; refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, pad_apply, of_apply, Fin.append, Fin.addCases]
  split_ifs <;> first | omega | simp [Fin.subNat, Fin.castLT, Nat.sub_sub])
theorem elementaryBlock_append_cols (h : i + m₁ ≤ k ∨ k + (m + m') ≤ i) (x : Fin m₁ → Fin m → kv v) (y : Fin m₁ → Fin m' → kv v) :
    put n i k (fun a => Fin.append (x a) (y a)) = put n i k x * put n i (k + m) y := Units.ext (by
  rw [Units.val_mul, elementaryBlock_val h, elementaryBlock_val (by omega), elementaryBlock_val (by omega), mul_add, mul_one, add_mul, pad_mul_apart (by omega), one_mul, add_zero, add_assoc]
  congr 1; refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, pad_apply, of_apply, Fin.append, Fin.addCases]
  split_ifs <;> first | omega | simp [Fin.subNat, Fin.castLT, Nat.sub_sub])

section spot
variable (h : i + m ≤ n) (a a' : GLv v m)
include h
theorem spot_val : (spot n i a).val = 1 + pad n i i (a.val - 1) := by
  rw [spot, put, ← toGL_val (x := 1 + pad n i i (a.val - 1)) (IsUnit.of_mul_eq_one (1 + pad n i i (a⁻¹.val - 1)) (by
    simp only [mul_add, add_mul, pad_mul h, mul_sub, sub_mul, Units.mul_inv, mul_one, one_mul, pad_sub]; abel))]
  congr 2; refine Matrix.ext fun a b => ?_
  simp only [of_apply, Matrix.add_apply, pad_apply, one_apply, Fin.ext_iff, Matrix.sub_apply, of_symm_apply]
  split_ifs <;> first | omega | simp
theorem spot_apply (r s) : (spot n i a).val r s =
    if h : (i ≤ r.val ∧ i ≤ s.val) ∧ r.val - i < m ∧ s.val - i < m then a.val ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else if r = s then 1 else 0 := by
  simp only [spot_val h, Matrix.add_apply, pad_apply, one_apply, Fin.ext_iff, Matrix.sub_apply]
  split_ifs <;> first | omega | simp
theorem spot_mul : spot n i (a * a') = spot n i a * spot n i a' := Units.ext (by
  simp only [Units.val_mul, spot_val h, mul_add, add_mul, pad_mul h, mul_sub, sub_mul, mul_one, one_mul, pad_sub]; abel)
theorem spot_one : spot n i (1 : GLv v m) = 1 := by simpa using spot_mul h (1 : GLv v m) 1
theorem spot_inv : spot n i a⁻¹ = (spot n i a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← spot_mul h, inv_mul_cancel, spot_one h])
theorem det_spot : (spot n i a).val.det = a.val.det := by rw [spot_val h, pad, det_one_add_mul_comm, ← Matrix.mul_assoc, transpose_inclusion_mul_self h]; simp
theorem blockEmbedding_diagonal (s : Fin m → (kv v)ˣ) : spot n i (dg s) = dg fun r => if h : i ≤ r.val ∧ r.val - i < m then s ⟨_, h.2⟩ else 1 := by
  ext r c
  simp only [spot_apply h, dg, diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega
theorem spot_comm (h' : k + m' ≤ n) (e : i + m ≤ k ∨ k + m' ≤ i) (b : GLv v m') : spot n i a * spot n k b = spot n k b * spot n i a := Units.ext (by
  simp only [Units.val_mul, spot_val h, spot_val h', mul_add, add_mul, pad_mul_apart e, pad_mul_apart e.symm, mul_one, one_mul]; abel)
theorem spot_elementaryBlock_comm (e : i' + m₁ ≤ k' ∨ k' + m₂ ≤ i') (e₁ : i + m ≤ i' ∨ i' + m₁ ≤ i) (e₂ : k' + m₂ ≤ i ∨ i + m ≤ k') (x : Fin m₁ → Fin m₂ → kv v) :
    spot n i a * put n i' k' x = put n i' k' x * spot n i a := Units.ext (by
  simp only [Units.val_mul, spot_val h, elementaryBlock_val e, mul_add, add_mul, pad_mul_apart e₁, pad_mul_apart e₂, mul_one, one_mul]; abel)
theorem spot_mul_elementaryBlock (e : i + m ≤ k ∨ k + m₂ ≤ i) (x : Fin m → Fin m₂ → kv v) : spot n i a * put n i k x = put n i k (of.symm (a.val * of x)) * spot n i a := Units.ext (by
  simp only [Units.val_mul, spot_val h, elementaryBlock_val e, mul_add, add_mul, pad_mul_apart e.symm, pad_mul h, mul_one, one_mul, Equiv.apply_symm_apply]
  rw [Matrix.sub_mul, Matrix.one_mul, pad_sub (_ * _)]; abel)
theorem elementaryBlock_mul_spot (e : k + m₁ ≤ i ∨ i + m ≤ k) (x : Fin m₁ → Fin m → kv v) : put n k i x * spot n i a = spot n i a * put n k i (of.symm (of x * a.val)) := Units.ext (by
  simp only [Units.val_mul, spot_val h, elementaryBlock_val e, mul_add, add_mul, pad_mul_apart e.symm, pad_mul h, mul_one, one_mul, Equiv.apply_symm_apply]
  rw [Matrix.mul_sub, Matrix.mul_one, pad_sub (_ * _)]; abel)
theorem spot_spot (h' : k + m' ≤ m) (b : GLv v m') : spot n i (spot m k b) = spot n (i + k) b := Units.ext (by
  rw [spot_val h, spot_val h', spot_val (by omega), add_sub_cancel_left, pad_pad h' h'])
theorem spot_elementaryBlock_eq (e : i' + m₁ ≤ k' ∨ k' + m₂ ≤ i') (e₁ : i' + m₁ ≤ m) (e₂ : k' + m₂ ≤ m) (x : Fin m₁ → Fin m₂ → kv v) : spot n i (put m i' k' x) = put n (i + i') (i + k') x :=
  Units.ext (by rw [spot_val h, elementaryBlock_val e, elementaryBlock_val (by omega), add_sub_cancel_left, pad_pad e₁ e₂])
variable {a}
theorem blockEmbedding_mem_maximalCompact₂ (ha : a ∈ KO v m) : spot n i a ∈ KO v n := mem_integralGL_iff_norm_det_eq_one.2 ⟨fun r s => by rw [spot_apply h]; split_ifs <;> simp [(mem_integralGL_iff_norm_det_eq_one.1 ha).1], det_spot h a ▸ (mem_integralGL_iff_norm_det_eq_one.1 ha).2⟩
theorem spot_Kl (ha : a ∈ PrincipalCongruenceSubgroup₉ v m t) : spot n i a ∈ PrincipalCongruenceSubgroup₉ v n t := ⟨blockEmbedding_mem_maximalCompact₂ h ha.1, by rw [spot_val h, add_sub_cancel_left]; exact norm_pad_le (norm_nonneg _) ha.2⟩
theorem uni_spot (ha : Uni a) : Uni (spot n i a) := fun r s c => by
  rw [spot_apply h]
  split
  · rw [ha _ _ (by simp only [Fin.le_def] at c ⊢; omega)]; simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · rfl
variable (a) in
theorem sup_spot : sup 0 (spot n i a) = sup 0 a := by
  have e : (inc (kv v) n i m)ᵀ * (shift (kv v) n * inc (kv v) n i m) = shift (kv v) m := Matrix.ext fun r s => by rw [transpose_inclusion_mul_apply h, mul_inc_apply h]; simp [shift, add_assoc]
  have z (n) : (shift (kv v) n).trace = 0 := by simpa [sup_one] using (sup_eq_trace (1 : GLv v n)).symm
  rw [sup_eq_trace, sup_eq_trace, spot_val h, mul_add, trace_add, mul_one, z, pad, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc (shift _ n), ← Matrix.mul_assoc, e, mul_sub, trace_sub, mul_one, z]
  simp
end spot
theorem spot_zero (le : m ≤ n) (a : GLv v m) : spot n 0 a = up le a := by ext r s; simp [spot_apply (show 0 + m ≤ n by omega), up_apply]
theorem spot_self (a : GLv v n) : spot n 0 a = a := by rw [spot_zero le_rfl, up_self]

end GeneralLinearForms.Deligne
