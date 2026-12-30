import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.BlockMatrixValues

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
open GeneralLinearForms.Main.Top

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' m₁ m₂ i k i' k' l j : ℕ} {t : kv v}

theorem blockDiag_eq_blockEmbedding_mul (a : GLv v m₁) (b : GLv v m₂) : bl a b = spot _ 0 a * spot _ m₁ b := Units.ext (by
  rw [Units.val_mul, spot_val (by omega), spot_val le_rfl, mul_add, mul_one, add_mul, pad_mul_apart (by omega), one_mul, add_zero]
  refine Matrix.ext fun r s => ?_
  induction r using Fin.addCases <;> induction s using Fin.addCases <;> simp [bl, pad_apply, one_apply, Fin.ext_iff, Fin.is_lt, (Fin.is_lt _).not_ge] <;> omega)
theorem blockDiag_val_eq_fromBlocks (a : GLv v m₁) (b : GLv v m₂) : (bl a b).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 b.val) := rfl
theorem blockDiag_mul_blockDiag₂ (a a' : GLv v m₁) (b b' : GLv v m₂) : bl (a * a') (b * b') = bl a b * bl a' b' := Units.ext (by simp [bl, fromBlocks_multiply])
theorem blockDiag_one_one₄ : bl (1 : GLv v m₁) (1 : GLv v m₂) = 1 := Units.ext (by simp [bl])
theorem det_blockDiag_val (a : GLv v m₁) (b : GLv v m₂) : (bl a b).val.det = a.val.det * b.val.det := by simp [bl]
theorem unipotent_blockDiag {a : GLv v m₁} {b : GLv v m₂} (ha : Uni a) (hb : Uni b) : Uni (bl a b) ∧ sup 0 (bl a b) = sup 0 a + sup 0 b := by
  have h := uni_spot (show 0 + m₁ ≤ m₁ + m₂ by omega) ha
  rw [blockDiag_eq_blockEmbedding_mul, sup_mul h (uni_spot le_rfl hb), sup_spot (by omega), sup_spot le_rfl]; exact ⟨uni_mul h (uni_spot le_rfl hb), rfl⟩
theorem blockDiag_mem_maximalCompact {a : GLv v m₁} {b : GLv v m₂} (ha : a ∈ KO v m₁) (hb : b ∈ KO v m₂) : bl a b ∈ KO v (m₁ + m₂) := blockDiag_eq_blockEmbedding_mul a b ▸ mul_mem (blockEmbedding_mem_maximalCompact₂ (by omega) ha) (blockEmbedding_mem_maximalCompact₂ le_rfl hb)
theorem bl_mem_Kl {a : GLv v m₁} {b : GLv v m₂} (ha : a ∈ PrincipalCongruenceSubgroup₉ v m₁ t) (hb : b ∈ PrincipalCongruenceSubgroup₉ v m₂ t) : bl a b ∈ PrincipalCongruenceSubgroup₉ v (m₁ + m₂) t := blockDiag_eq_blockEmbedding_mul a b ▸ (congr v _ t).mul_mem (spot_Kl (by omega) ha) (spot_Kl le_rfl hb)
theorem blockEmbedding_blockDiag (h : i + (m₁ + m₂) ≤ n) (a : GLv v m₁) (b : GLv v m₂) : spot n i (bl a b) = spot n i a * spot n (i + m₁) b := by
  rw [blockDiag_eq_blockEmbedding_mul, spot_mul h, spot_spot h (by omega), spot_spot h le_rfl, add_zero]
theorem lower_val (x : Fin m₂ → Fin m₁ → kv v) : (lower x).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (of x) 1) := Matrix.ext fun r s => by
  rw [lower, offDiagBlock_apply (by omega)]
  induction r using Fin.addCases <;> induction s using Fin.addCases <;> simp [one_apply, Fin.ext_iff, Fin.is_lt, (Fin.is_lt _).not_ge] <;> omega
theorem lower_add (x y : Fin m₂ → Fin m₁ → kv v) : lower (x + y) = lower x * lower y := elementaryBlock_add (by omega) x y
theorem lower_zero : lower (0 : Fin m₂ → Fin m₁ → kv v) = 1 := elementaryBlock_zero (by omega)
theorem lower_neg (x : Fin m₂ → Fin m₁ → kv v) : lower (-x) = (lower x)⁻¹ := elementaryBlock_neg (by omega) x
theorem det_lower (x : Fin m₂ → Fin m₁ → kv v) : (lower x).val.det = 1 := det_elementaryBlock (by omega) x
theorem lower_Kl (ht : ‖t‖ < 1) {x : Fin m₂ → Fin m₁ → kv v} (hx : ‖x‖ ≤ ‖t‖) : lower x ∈ PrincipalCongruenceSubgroup₉ v (m₁ + m₂) t := elementaryBlock_mem_Kl (by omega) ht hx
theorem continuous_lower : Continuous (lower : (Fin m₂ → Fin m₁ → kv v) → GLv v (m₁ + m₂)) := continuous_offDiagBlock (by omega)
theorem lower_mul_blockDiag (x : Fin m₂ → Fin m₁ → kv v) (a : GLv v m₁) (b : GLv v m₂) : lower x * bl a b = bl a b * lower (of.symm (b⁻¹.val * of x * a.val)) :=
  Units.ext (by simp [lower_val, bl, fromBlocks_multiply, ← Matrix.mul_assoc])

theorem cycle_pow_apply (h : m ≤ n) (a b) : (signedCycle n ^ m : GLv v n).val a b = if b.val = a.val + m then 1 else if a.val + m = b.val + n then (-1) ^ (n - 1) else 0 := by
  set C : Matrix (Fin n) (Fin n) (kv v) := of fun a b => if b.val = a.val + 1 then 1 else if a.val + 1 = n ∧ b.val = 0 then (-1) ^ (n - 1) else 0 with hC
  have e (x : Matrix (Fin n) (Fin n) (kv v)) (a b) : (C * x) a b = if h : a.val + 1 < n then x ⟨_, h⟩ b else (-1) ^ (n - 1) * x ⟨0, a.pos⟩ b := by
    rw [mul_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨_, h⟩ (fun c _ e => by have : c.val ≠ a + 1 := fun e' => e (Fin.ext e'); simp [hC, this, h.ne]) (by simp)]; simp [hC]
    · rw [Finset.sum_eq_single ⟨0, a.pos⟩ (fun c _ e => by have : c.val ≠ 0 := fun e' => e (Fin.ext e'); simp [hC, this, show c.val ≠ a + 1 by omega]) (by simp)]
      simp [hC, show a.val + 1 = n by omega, a.pos.ne]
  have u : IsUnit C := IsUnit.of_mul_eq_one Cᵀ (Matrix.ext fun a b => by
    rw [e]; simp only [hC, transpose_apply, of_apply, one_apply, Fin.ext_iff, and_true]
    split_ifs <;> first | omega | tauto | simp [← mul_pow])
  induction m generalizing a with
  | zero => simp only [pow_zero, Units.val_one, one_apply, Fin.ext_iff]; split_ifs <;> first | omega | rfl
  | succ m ih => rw [pow_succ', Units.val_mul, show (signedCycle n).val = C from toGL_val u, e]; simp only [ih (by omega)]; split_ifs <;> first | omega | simp
section cycle
variable (h : m ≤ n)
include h
theorem cycle_inc (e : i = i' + m) (le : i + l ≤ n) : (signedCycle n ^ m : GLv v n).val * inc (kv v) n i l = inc (kv v) n i' l := Matrix.ext fun a b => by
  rw [mul_inc_apply le, cycle_pow_apply h]; simp only [inc, of_apply]; split_ifs <;> first | omega | rfl
theorem cycle_inc' (e : i' + m = i + n) (le : i + l ≤ m) : (signedCycle n ^ m : GLv v n).val * inc (kv v) n i l = (-1 : kv v) ^ (n - 1) • inc (kv v) n i' l := Matrix.ext fun a b => by
  rw [mul_inc_apply (by omega), cycle_pow_apply h]; simp only [inc, of_apply, Matrix.smul_apply]; split_ifs <;> first | omega | simp
theorem inc_cycle (e : i = i' + m) (le : i + l ≤ n) : (inc (kv v) n i' l)ᵀ * (signedCycle n ^ m : GLv v n).val = (inc (kv v) n i l)ᵀ := Matrix.ext fun a b => by
  rw [transpose_inclusion_mul_apply (by omega), cycle_pow_apply h]; simp only [inc, of_apply, transpose_apply]; split_ifs <;> first | omega | rfl
theorem inc_cycle' (e : i' + m = i + n) (le : i + l ≤ m) : (inc (kv v) n i' l)ᵀ * (signedCycle n ^ m : GLv v n).val = (-1 : kv v) ^ (n - 1) • (inc (kv v) n i l)ᵀ := Matrix.ext fun a b => by
  rw [transpose_inclusion_mul_apply (by omega), cycle_pow_apply h]; simp only [inc, of_apply, transpose_apply, Matrix.smul_apply]; split_ifs <;> first | omega | simp
theorem cycle_spot (e : i = i' + m) (le : i + l ≤ n) (a : GLv v l) : signedCycle n ^ m * spot n i a = spot n i' a * signedCycle n ^ m := Units.ext (by
  rw [Units.val_mul, Units.val_mul, spot_val le, spot_val (by omega), mul_add, add_mul, mul_one, one_mul, pad, pad, Matrix.mul_assoc _ _ᵀ, inc_cycle h e le, ← cycle_inc h e le]
  simp only [Matrix.mul_assoc])
theorem cycle_spot' (e : i' + m = i + n) (le : i + l ≤ m) (a : GLv v l) : signedCycle n ^ m * spot n i a = spot n i' a * signedCycle n ^ m := Units.ext (by
  rw [Units.val_mul, Units.val_mul, spot_val (by omega), spot_val (by omega), mul_add, add_mul, mul_one, one_mul, pad, pad, Matrix.mul_assoc _ _ᵀ, inc_cycle' h e le]
  simp only [← Matrix.mul_assoc, cycle_inc' h e le, Matrix.mul_smul, Matrix.smul_mul])
theorem signedCycle_pow_mul_elementaryBlock (e : i = i' + m) (le : i + m₁ ≤ n) (e' : k = k' + m) (le' : k + m₂ ≤ n) (d : i + m₁ ≤ k ∨ k + m₂ ≤ i) (x : Fin m₁ → Fin m₂ → kv v) :
    signedCycle n ^ m * put n i k x = put n i' k' x * signedCycle n ^ m := Units.ext (by
  rw [Units.val_mul, Units.val_mul, elementaryBlock_val d, elementaryBlock_val (by omega), mul_add, add_mul, mul_one, one_mul, pad, pad, Matrix.mul_assoc _ _ᵀ, inc_cycle h e' le', ← cycle_inc h e le]
  simp only [Matrix.mul_assoc])
theorem signedCycle_pow_mul_elementaryBlock_smul (e : i = i' + m) (le : i + m₁ ≤ n) (e' : k' + m = k + n) (le' : k + m₂ ≤ m) (x : Fin m₁ → Fin m₂ → kv v) :
    signedCycle n ^ m * put n i k ((-1 : kv v) ^ (n - 1) • x) = put n i' k' x * signedCycle n ^ m := Units.ext (by
  rw [Units.val_mul, Units.val_mul, elementaryBlock_val (by omega), elementaryBlock_val (by omega), mul_add, add_mul, mul_one, one_mul, pad, pad, Matrix.mul_assoc _ _ᵀ, inc_cycle' h e' le', ← cycle_inc h e le]
  simp only [Matrix.mul_assoc, ← smul_of, Matrix.mul_smul, Matrix.smul_mul])
end cycle

theorem norm_det_pos (h : GLv v m) : 0 < ‖h.val.det‖ := norm_pos_iff.2 (GeneralLinearGroup.det h).ne_zero
theorem norm_det (h : GLv v m) : ‖h.val.det‖ = q v ^ (-degree h) :=
  (((adelic_analysis_basis_statement K).nrm v _).2.1 (degree h)).1 (by rw [degree, neg_neg, WithZero.exp_log (by simpa using (norm_det_pos h).ne')])
theorem degree_eq {h : GLv v m} {d : ℤ} : degree h = d ↔ ‖h.val.det‖ = q v ^ (-d) := by rw [norm_det, (zpow_right_injective₀ (one_pos.trans one_lt_q) one_lt_q.ne').eq_iff, neg_inj]
theorem degree_of_det {g : GLv v n} {a : GLv v m} {b : GLv v m'} (h : g.val.det = a.val.det * b.val.det) : degree g = degree a + degree b :=
  degree_eq.2 (by rw [h, norm_mul, norm_det, norm_det, neg_add, zpow_add₀ (one_pos.trans one_lt_q).ne'])
theorem degree_mul (a b : GLv v m) : degree (a * b) = degree a + degree b := degree_of_det (det_mul _ _)
theorem degree_blockDiag (a : GLv v m₁) (b : GLv v m₂) : degree (bl a b) = degree a + degree b := degree_of_det (det_blockDiag_val a b)
theorem degree_unit {h : GLv v m} (e : ‖h.val.det‖ = 1) : degree h = 0 := degree_eq.2 (by simpa)
theorem degree_one : degree (1 : GLv v m) = 0 := degree_unit (by simp)
theorem degree_inv (h : GLv v m) : degree h⁻¹ = -degree h := eq_neg_of_add_eq_zero_left (by rw [← degree_mul, inv_mul_cancel, degree_one])
theorem degree_uni {u : GLv v m} (h : Uni u) : degree u = 0 := degree_unit (by simp [uni_det h])
theorem degree_eq_zero_of_mem_maximalCompact {o : GLv v m} (h : o ∈ KO v m) : degree o = 0 := degree_unit (mem_integralGL_iff_norm_det_eq_one.1 h).2
theorem degree_lower (x : Fin m₂ → Fin m₁ → kv v) : degree (lower x) = 0 := degree_unit (by simp [det_lower])
theorem degree_cell (L : Place v) {o : GLv v m} (h : o ∈ KO v m) (l : Fin m → ℤ) : degree (dg (fun i => L.ϖ ^ l i) * o) = ∑ i, l i := degree_eq.2 (norm_det_cell L h l)
theorem absDet_eq (h : GLv v m) (x : ℝ) : absDet h x = ((q v ^ (-(degree h * x)) : ℝ) : ℂ) := by
  rw [absDet, norm_det, ← Real.rpow_intCast, ← Real.rpow_mul (one_pos.trans one_lt_q).le]; simp
theorem absDet_ne_zero (h : GLv v m) (x : ℝ) : absDet h x ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_det_pos h) x).ne'
theorem absDet_add (h : GLv v m) (x y : ℝ) : absDet h (x + y) = absDet h x * absDet h y := by simp [absDet, Real.rpow_add (norm_det_pos h)]
theorem absDet_zero (h : GLv v m) : absDet h 0 = 1 := by simp [absDet]
theorem absDet_neg (h : GLv v m) (x : ℝ) : absDet h (-x) = (absDet h x)⁻¹ := by simp [absDet, Real.rpow_neg]
theorem absDet_mul (a b : GLv v m) (x : ℝ) : absDet (a * b) x = absDet a x * absDet b x := by simp [absDet, Real.mul_rpow]
theorem absDet_blockDiag (a : GLv v m₁) (b : GLv v m₂) (x : ℝ) : absDet (bl a b) x = absDet a x * absDet b x := by simp [absDet, det_blockDiag_val, Real.mul_rpow]
theorem absDet_unit {h : GLv v m} (e : degree h = 0) (x : ℝ) : absDet h x = 1 := by simp [absDet_eq, e]
theorem absDet_one (x : ℝ) : absDet (1 : GLv v m) x = 1 := absDet_unit degree_one x
theorem absDet_inv (h : GLv v m) (x : ℝ) : absDet h⁻¹ x = absDet h (-x) := by simp [absDet_eq, degree_inv]
theorem modulus_mul (a a' : GLv v m₁) (b b' : GLv v m₂) : modulus (a * a') (b * b') = modulus a b * modulus a' b' := by simp only [modulus, absDet_mul]; ring
theorem modulus_ne_zero (a : GLv v m₁) (b : GLv v m₂) : modulus a b ≠ 0 := mul_ne_zero (absDet_ne_zero _ _) (absDet_ne_zero _ _)
theorem modulus_unit {a : GLv v m₁} {b : GLv v m₂} (ha : degree a = 0) (hb : degree b = 0) : modulus a b = 1 := by simp [modulus, absDet_unit ha, absDet_unit hb]

end GeneralLinearForms.Deligne
