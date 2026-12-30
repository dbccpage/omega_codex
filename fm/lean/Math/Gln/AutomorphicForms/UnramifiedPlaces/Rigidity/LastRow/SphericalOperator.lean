import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.LastRow.Kernels

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction)
open GeneralLinearForms.Arcs (intAt muAt IsLocal pol Mv ft zl yl IsLocalZetaExpansion InClass ordAt s_haar)
open GeneralLinearForms.Arcs.LocalZetaIntegralTheory (uk isStep_localZetaCoeff hasSum_localZetaCoeff)
open RamanujanBound.Change (IsStep localAdditiveCharacter₂ SelfDual)
variable {r n : ℕ} {v : Pl ℚ}

theorem hasMirabolicBlocks_blockEmbedding {R : Type} [CommRing R] (a : GL (Fin r) R) : HasMirabolicBlocks (up r.le_succ a).val a.val 0 := by
  have e : ∀ i j, (up r.le_succ a).val i j = (1 + inc R (r + 1) r * (a.val - 1) * (inc R (r + 1) r)ᵀ : Matrix _ _ R) i j := fun _ _ => rfl
  have ne : ∀ i : Fin r, i.castSucc ≠ Fin.last r := fun i => (Fin.castSucc_lt_last i).ne
  have n1 : ∀ i : Fin r, ¬r = i.val := fun i => i.2.ne'
  constructor <;> intros <;> simp [e, inc, mul_apply, one_apply, ne, (ne _).symm, n1, Fin.val_inj]

theorem cont_up : Continuous (up r.le_succ : AdicGeneralLinear v r → AdicGeneralLinear v (r + 1)) :=
  .units_map _ (continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const))

def ColInv (F : AdicGeneralLinear v (r + 1) → ℂ) : Prop := ∀ (p : AdicGeneralLinear v (r + 1)) (a : AdicGeneralLinear v r) y, HasMirabolicBlocks p.val a.val y → (∀ i, ‖y i‖ ≤ 1) → F p = F (up r.le_succ a)

theorem colInv_of_whittaker (L : St_local) {W : AdicGeneralLinear v (r + 1) → ℂ} (hW : IsLocalWhittakerFunction v W) : ColInv W := fun p a y h hy => by
  have h1 : HasMirabolicBlocks (p * up r.le_succ a⁻¹).val 1 y := by simpa using h.mul (hasMirabolicBlocks_blockEmbedding a⁻¹)
  have h2 := (h1.le hy).2 fun i j => by rw [one_apply]; split_ifs <;> simp
  have h3 : ‖sup 0 (p * up r.le_succ a⁻¹)‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      split_ifs
      exacts [h2 i j, by simp]
  have h4 := (L.dual v _).2 h3 1 (by simp)
  have := hW _ (up r.le_succ a) h1.uni
  rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, ← mul_one (sup _ _), h4, one_mul] at this

theorem col_mul {W : AdicGeneralLinear v (r + 1) → ℂ} (hW : ColInv W) {h : AdicGeneralLinear v r} (hh : IsIntegralAt₂ h) : ColInv fun x => W (up r.le_succ h * x) := fun p a y H hy => by
  have := hW (up r.le_succ h * p) (h * a) _ ((hasMirabolicBlocks_blockEmbedding h).mul H) fun i => by
    have := sum_int one_pos (a := h.val i) (b := y) (fun l => by simpa using hh i l) hy
    simpa [mulVec, dotProduct] using this
  simpa using this

variable (v) in
def LastRowCongruence₃ (m : ℕ) (p : (Fin (r + 1) → v.adicCompletion ℚ) × (Fin r → v.adicCompletion ℚ)) : Prop :=
  (∀ b, ‖p.1 b - (1 : Matrix _ _ _) (Fin.last r) b‖ * q v ^ m ≤ 1) ∧ ∀ i, ‖p.2 i‖ ≤ 1

theorem LastRowCongruence₃.one {m : ℕ} (hm : 1 ≤ m) {p} (h : LastRowCongruence₃ (r := r) v m p) : ‖p.1 (Fin.last r)‖ = 1 := by
  have h1 := h.1 (Fin.last r)
  rw [one_apply_eq] at h1
  have h2 : ‖p.1 (Fin.last r) - 1‖ < ‖(1 : v.adicCompletion ℚ)‖ := by
    have := one_lt_pow₀ (q1 v) (show m ≠ 0 by omega)
    rw [norm_one]; nlinarith [norm_nonneg (p.1 (Fin.last r) - 1)]
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne
  rwa [sub_add_cancel, max_eq_right h2.le, norm_one] at this

theorem pt {m j : ℕ} (hm : 1 ≤ m) {F : AdicGeneralLinear v (r + 1) → ℂ} (hF : ColInv F) (fx : Fix v (.id _) (princ v (r + 1) m) F) (x : AdicGeneralLinear v (r + 1)) (a : AdicGeneralLinear v r)
    (hc : LastRowCongruence₃ v m (x.val (Fin.last r), fun i => x.val i.castSucc (Fin.last r)))
    (ha : ∀ i j, a.val i j = x.val i.castSucc j.castSucc - x.val i.castSucc (Fin.last r) * x.val (Fin.last r) j.castSucc / x.val (Fin.last r) (Fin.last r)) :
    (‖x.val.det‖ ^ (r + 1))⁻¹ • (rowKer v m j x * F x) =
      (q v ^ ((j : ℝ) * (1 - r / 2)) : ℝ) * ((‖a.val.det‖ ^ r)⁻¹ • if IsIntegralAt₂ a ∧ ordDet a = j then F (up r.le_succ a) else 0) := by
  have d1 : ‖x.val (Fin.last r) (Fin.last r)‖ = 1 := hc.one hm
  have d0 : x.val (Fin.last r) (Fin.last r) ≠ 0 := norm_ne_zero_iff.1 (by rw [d1]; exact one_ne_zero)
  obtain ⟨p, hp⟩ := exists_Mir_block a.val fun i => x.val i.castSucc (Fin.last r) / x.val (Fin.last r) (Fin.last r)
  have hy : ∀ i : Fin r, ‖x.val i.castSucc (Fin.last r) / x.val (Fin.last r) (Fin.last r)‖ ≤ 1 := fun i => by rw [norm_div, d1, div_one]; exact hc.2 i
  obtain ⟨P, rfl⟩ : ∃ P : AdicGeneralLinear v (r + 1), P.val = p := ⟨GeneralLinearGroup.mkOfDetNeZero p (hp.det ▸ Arcs.LocalHaarMeasure.det_ne a), rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : AdicGeneralLinear v (r + 1), k.val = (1 : Matrix _ _ _).updateRow (Fin.last r) (x.val (Fin.last r)) := ⟨GeneralLinearGroup.mkOfDetNeZero _ ((det_low (x.val (Fin.last r))).trans_ne d0), rfl⟩
  have e : x = P * k := Units.ext (by rw [Units.val_mul, hk]; exact hp.fact d0 ha)
  have k2 : ∀ i j, ‖(k.val - 1) i j‖ * q v ^ m ≤ 1 := fun i j => by
    rw [Matrix.sub_apply, hk, updateRow_apply]
    split_ifs with c
    · rw [c]; exact hc.1 j
    · simp
  have k1 : k ∈ KO v (r + 1) := mem_K.2 ⟨fun i j => by
    have := IsUltrametricDist.norm_add_le_max ((k.val - 1) i j) ((1 : Matrix _ _ (v.adicCompletion ℚ)) i j)
    rw [Matrix.sub_apply, sub_add_cancel] at this
    exact this.trans (max_le (small (k2 i j)) ((mem_K.1 (one_mem _)).1 i j)), by rw [hk, det_low, d1]⟩
  have e1 : F x = F (up r.le_succ a) := (congrArg F e).trans ((fx k ⟨k1, k2⟩ P).trans (hF P a _ hp hy))
  have e2 : ‖x.val.det‖ = ‖a.val.det‖ := by rw [congrArg Units.val e, Units.val_mul, det_mul, norm_mul, (mem_K.1 k1).2, mul_one, hp.det]
  have e3 : IsIntegralAt₂ x ↔ IsIntegralAt₂ a := Iff.trans
    ⟨fun H => by simpa [← eq_mul_inv_of_mul_eq e.symm] using isIntegralAt_mul_of_integral H (mem_K.1 (inv_mem k1)).1, fun H => e ▸ isIntegralAt_mul_of_integral (x := P) H (mem_K.1 k1).1⟩ (hp.le hy)
  rw [rowKer, e1, e2, ord_eq e2]
  by_cases c : IsIntegralAt₂ a ∧ ordDet a = j
  · rw [if_pos c, if_pos ⟨e3.2 c.1, c.2, hc.1⟩, norm_det, c.2, real_smul, real_smul, ← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul]
    have := q0 v
    simp only [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul this.le, ← Real.rpow_neg this.le, ← Real.rpow_add this]
    congr 3; push_cast; ring
  · rw [if_neg c, if_neg fun d => c ⟨e3.1 d.1, d.2.1⟩]; simp

theorem key' {m : ℕ} (hm : 1 ≤ m) : ∃ κ : ℂ, ∀ (j : ℕ) (F : AdicGeneralLinear v (r + 1) → ℂ), ColInv F → Fix v (.id _) (princ v (r + 1) m) F →
    (intAt fun x => rowKer v m j x * F x) = κ * ((q v ^ ((j : ℝ) * (1 - r / 2)) : ℝ) * intAt fun a : AdicGeneralLinear v r => if IsIntegralAt₂ a ∧ ordDet a = j then F (up r.le_succ a) else 0) := by
  have V0 : volume.real {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨Arcs.LocalHaarMeasure.vol_U_ne, (Arcs.LocalHaarMeasure.vol_U_le.trans_lt ENNReal.one_lt_top).ne⟩
  refine ⟨((volume.real {x : Mv (r + 1) v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1})⁻¹ : ℝ) * (∫ p, if LastRowCongruence₃ (r := r) v m p then (1 : ℂ) else 0) *
    (volume.real {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} : ℝ), fun j F hF fx => ?_⟩
  have s := split (K := v.adicCompletion ℚ) (r := r) (fun p i j => p.2 i * p.1 j.castSucc / p.1 (Fin.last r)) (by fun_prop) (fun p => if LastRowCongruence₃ v m p then 1 else 0)
    fun A => (q v ^ ((j : ℝ) * (1 - r / 2)) : ℝ) * if h : IsUnit (of A) then (‖(of A).det‖ ^ r)⁻¹ •
      (if IsIntegralAt₂ h.unit ∧ ordDet h.unit = j then F (up r.le_succ h.unit) else 0) else 0
  rw [integral_const_mul] at s
  unfold intAt
  rw [(integral_congr_ae (.of_forall fun x => ?_)).trans s]
  · have : ((volume.real {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} : ℝ) : ℂ) ≠ 0 := by exact_mod_cast V0
    rw [real_smul, real_smul]; push_cast; field_simp
  beta_reduce
  by_cases c : LastRowCongruence₃ v m (x (Fin.last r), fun i => x i.castSucc (Fin.last r))
  · have d0 : x (Fin.last r) (Fin.last r) ≠ 0 := norm_ne_zero_iff.1 (by rw [show ‖x (Fin.last r) (Fin.last r)‖ = 1 from c.one hm]; exact one_ne_zero)
    rw [if_pos c, one_mul]
    generalize hA : ((fun i j : Fin r => x i.castSucc j.castSucc) - fun i j : Fin r => x i.castSucc (Fin.last r) * x (Fin.last r) j.castSucc / x (Fin.last r) (Fin.last r)) = A
    have ha : ∀ i j, of A i j = of x i.castSucc j.castSucc - of x i.castSucc (Fin.last r) * of x (Fin.last r) j.castSucc / of x (Fin.last r) (Fin.last r) :=
      fun i j => by subst hA; rfl
    obtain ⟨p, hp⟩ := exists_Mir_block (of A) fun i => of x i.castSucc (Fin.last r) / of x (Fin.last r) (Fin.last r)
    have e : IsUnit (of x) ↔ IsUnit (of A) := by
      have e0 : (of x).det = (of A).det * x (Fin.last r) (Fin.last r) := by
        rw [← hp.det, ← det_low (x (Fin.last r)), ← det_mul]; exact congrArg _ (HasMirabolicBlocks.fact (x := of x) d0 ha hp)
      rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, e0, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
      exact mul_ne_zero_iff.trans (and_iff_left d0)
    by_cases h : IsUnit (of A)
    · rw [dif_pos h, dif_pos (e.2 h)]
      exact pt hm hF fx (e.2 h).unit h.unit c ha
    · rw [dif_neg h, dif_neg (mt e.1 h), mul_zero]
  · rw [if_neg c, zero_mul]
    split_ifs with h
    · rw [rowKer, if_neg fun d => c ⟨d.2.2, fun i => d.1 _ _⟩]; simp
    · rfl

theorem int_ind {U : Set (AdicGeneralLinear v n)} (hU : IsOpen U) {F : AdicGeneralLinear v n → ℂ} (h : ∀ x, F x = if x ∈ U then 1 else 0) : intAt F = vol U := by
  rw [s_haar.int, vol, ← integral_indicator_one hU.measurableSet, ← integral_complex_ofReal]
  congr 1; funext x
  rw [h, Set.indicator_apply]; split_ifs <;> simp

theorem mem_row {m : ℕ} {x : AdicGeneralLinear v (r + 1)} : x ∈ lastRowCongruence v (r + 1) m ↔ x ∈ KO v (r + 1) ∧ ∀ b, ‖(x.val - 1) (Fin.last r) b‖ * q v ^ m ≤ 1 :=
  and_congr_right fun _ => ⟨fun h b => h _ b rfl, fun h i b e => by rw [show i = Fin.last r from Fin.ext (by simpa using e)]; exact h b⟩

theorem key (L : St_local) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {F : AdicGeneralLinear v (r + 1) → ℂ} (hF : ColInv F) (fx : Fix v (.id _) (princ v (r + 1) m) F) :
    (intAt fun x => rowKer v m j x * F x) =
      vol (lastRowCongruence v (r + 1) m) * ((q v ^ ((j : ℝ) * (1 - r / 2)) : ℝ) * intAt fun a : AdicGeneralLinear v r => if IsIntegralAt₂ a ∧ ordDet a = j then F (up r.le_succ a) else 0) := by
  obtain ⟨κ, h⟩ := key' (v := v) (r := r) hm
  have := h 0 (fun _ => 1) (fun _ _ _ _ _ => rfl) fun _ _ _ => rfl
  rw [int_ind (L.grp v (r + 1) m (lastRowCongruence v (r + 1) m) (by simp)).2.1 fun x => by simp [rowKer, mem_row, mem_maximalCompact_iff_ordDet, and_assoc],
    int_ind (U := KO v r) RamanujanBound.Cusp.Bounded.isOpen_maximalCompact fun x => by simp [mem_maximalCompact_iff_ordDet], vol, vol, Measure.real, Measure.real,
    show muAt r v (KO v r : Set (AdicGeneralLinear v r)) = 1 from Arcs.LocalHaarMeasure.one] at this
  rw [h j F hF fx, vol, Measure.real, this]; simp

theorem ker_left (L : St_local) {m j : ℕ} {k : AdicGeneralLinear v (r + 1)} (hk : k ∈ lastRowCongruence v (r + 1) m) (x : AdicGeneralLinear v (r + 1)) : rowKer v m j (k * x) = rowKer v m j x := by
  have one : ∀ k ∈ lastRowCongruence v (r + 1) m, ∀ x : AdicGeneralLinear v (r + 1), (IsIntegralAt₂ x ∧ ordDet x = j ∧ ∀ b, ‖(x.val - 1) (Fin.last r) b‖ * q v ^ m ≤ 1) →
      IsIntegralAt₂ (k * x) ∧ ordDet (k * x) = j ∧ ∀ b, ‖((k * x).val - 1) (Fin.last r) b‖ * q v ^ m ≤ 1 := fun k hk x h => by
    obtain ⟨k1, k2⟩ := mem_row.1 hk
    refine ⟨isIntegralAt_mul_of_integral (mem_K.1 k1).1 h.1, (ord_eq ?_).trans h.2.1, fun b => ?_⟩
    · rw [Units.val_mul, det_mul, norm_mul, (mem_K.1 k1).2, one_mul]
    · rw [show (k * x).val - 1 = (k.val - 1) * x.val + (x.val - 1) by rw [Units.val_mul]; noncomm_ring]
      exact add_le (pow_pos (q0 v) m).le (sum_int (pow_pos (q0 v) m) k2 fun l => h.1 l b) (h.2.2 b)
  obtain ⟨K, hK⟩ := (L.grp v (r + 1) m (lastRowCongruence v (r + 1) m) (by simp)).2.2.1
  have hk' : k⁻¹ ∈ lastRowCongruence v (r + 1) m := by rw [← hK] at hk ⊢; exact K.inv_mem hk
  refine if_congr ⟨fun h => ?_, one k hk x⟩ rfl rfl
  have := one _ hk' _ h
  rwa [inv_mul_cancel_left] at this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
