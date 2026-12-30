import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.LastRow.OperatorNorm
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.LastRow.SphericalOperator

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction)
open GeneralLinearForms.Arcs (intAt muAt IsLocal pol Mv ft zl yl IsLocalZetaExpansion InClass ordAt s_haar)
open GeneralLinearForms.Arcs.LocalZetaIntegralTheory (uk isStep_localZetaCoeff hasSum_localZetaCoeff)
open GeneralLinearForms.WhittakerRays (act)
open RamanujanBound.Change (IsStep localAdditiveCharacter₂ SelfDual)
variable {r n : ℕ} {v : Pl ℚ}

theorem act_map (μ : AdicGeneralLinear v n →₀ ℂ) (φ : Fn n) (g : G ℚ n) (x : AdicGeneralLinear v n) : actAt v μ φ (g * finitePlaceEmbedding v x) = act μ (fun y => φ (g * finitePlaceEmbedding v y)) x := by
  unfold actAt act
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_mul _ _ _)]
  simp only [map_mul, mul_assoc]
theorem act_one (μ : AdicGeneralLinear v n →₀ ℂ) (φ : Fn n) (g : G ℚ n) : actAt v μ φ g = act μ (fun y => φ (g * finitePlaceEmbedding v y)) 1 := by rw [← act_map, map_one, mul_one]
theorem fix_of {U : Set (AdicGeneralLinear v n)} {φ : Fn n} (h : IsFixedByLocalSet v U φ) (g : G ℚ n) : Fix v (.id _) U fun y => φ (g * finitePlaceEmbedding v y) := fun x hx y => by
  simpa only [MonoidHom.id_apply, map_mul, ← mul_assoc] using h x hx _
theorem fixedAt_actAt_of_local {U U' : Set (AdicGeneralLinear v n)} {μ : AdicGeneralLinear v n →₀ ℂ} (H : ∀ W, Fix v (.id _) U W → Fix v (.id _) U' (act μ W)) {φ : Fn n} (h : IsFixedByLocalSet v U φ) : IsFixedByLocalSet v U' (actAt v μ φ) :=
  fun x hx g => by simpa only [act_map, act_one μ φ g, MonoidHom.id_apply, one_mul] using H _ (fix_of h g) x hx 1
theorem whittaker_act₂ (μ : AdicGeneralLinear v n →₀ ℂ) {W : AdicGeneralLinear v n → ℂ} (h : IsLocalWhittakerFunction v W) : IsLocalWhittakerFunction v (act μ W) := fun y g hy => by
  simp only [act, Finsupp.sum, Finset.mul_sum, mul_assoc, h y _ hy, mul_left_comm]
theorem sub_row {m : ℕ} : princ v n m ⊆ lastRowCongruence v n m := fun _ h => ⟨h.1, fun i j _ => h.2 i j⟩
theorem cont_of (L : St_local) {m : ℕ} {W : AdicGeneralLinear v n → ℂ} (h : Fix v (.id _) (princ v n m) W) : Continuous W := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ princ v n m := (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((L.grp v n m _ (by simp)).2.1.mem_nhds (by simp [princ]))
  filter_upwards [this] with y hy
  simpa using h _ hy x

structure Good (m e : ℕ) (κ : AdicGeneralLinear v r → ℂ) (B : ℝ) (μ : AdicGeneralLinear v (r + 1) →₀ ℂ) : Prop where
  fix : ∀ W, Fix v (.id _) (princ v (r + 1) m) W → Fix v (.id _) (lastRowCongruence v (r + 1) m) (act μ W)
  eq : ∀ W, Fix v (.id _) (princ v (r + 1) m) W → IsLocalWhittakerFunction v W → ∀ h : AdicGeneralLinear v r, IsIntegralAt₂ h → act μ W (up r.le_succ h) =
    (q v ^ ((e : ℝ) * (1 - r / 2)) : ℝ) * intAt fun y : AdicGeneralLinear v r => if ordDet y = e then κ y * W (up r.le_succ (h * y)) else 0
  le : ∀ (σ : Class (r + 1)) φ, σ.Has φ → IsFixedByLocalSet v (princ v (r + 1) m) φ → nrm (actAt v μ φ) ≤ B * q v ^ (2 * e / 3 : ℝ) * nrm φ

theorem first (L : St_local) (H : HilbertPeterssonConvolutionStatement) (Cl : St_class) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {B : ℝ}
    (hB : ∀ (σ : Class (r + 1)) φ, σ.Has φ → nrm (convolutionAt v (rowKer v m j) φ) ≤ B * q v ^ (2 * j / 3 : ℝ) * nrm φ) :
    ∃ μ : AdicGeneralLinear v (r + 1) →₀ ℂ, Good m j (fun y => if IsIntegralAt₂ y then 1 else 0) (q v ^ ((r + 1) * m) * B) μ := by
  have st : Step (rowKer (r := r) v m j) := rowKer_eq (r := r) (v := v) m j ▸ step_row m j
  have V1 := L.row v (r + 1) m
  have V0 : 0 < vol (lastRowCongruence v (r + 1) m) := pos_of_mul_pos_left (one_pos.trans_le V1) (pow_pos (q0 v) _).le
  obtain ⟨μ, -, hμ⟩ := (L.step v (r + 1) (fun x => (vol (lastRowCongruence v (r + 1) m) : ℂ)⁻¹ * rowKer v m j x) ⟨st.1.comp (_ * ·), st.2.mul_left⟩).2 m
  replace hμ : ∀ W, Fix v (.id _) (princ v (r + 1) m) W → ∀ g, act μ W g = (vol (lastRowCongruence v (r + 1) m) : ℂ)⁻¹ * intAt fun x => rowKer v m j x * W (g * x) := fun W h g => by
    simp only [← hμ W h g, s_haar.int, mul_assoc, integral_const_mul]
  refine ⟨μ, fun W h k hk g => ?_, fun W h hW y hy => ?_, fun σ φ h fx => ?_⟩
  · rw [hμ W h, hμ W h, s_haar.int, s_haar.int, ← integral_mul_left_eq_self (fun x => rowKer v m j x * W (g * x)) k]
    simp only [ker_left L hk, MonoidHom.id_apply, mul_assoc]
  · rw [hμ W h, key L hm j (col_mul (colInv_of_whittaker L hW) hy) fun k hk g => by simpa only [← mul_assoc] using h k hk _, inv_mul_cancel_left₀ (by exact_mod_cast V0.ne')]
    congr 2; funext a
    by_cases c : IsIntegralAt₂ a <;> simp [c]
  · have A := (Cl (r + 1) (by omega)).1 σ
    obtain ⟨T, T0⟩ := tri (H (r + 1) (by omega)) A
    have e : actAt v μ φ = (vol (lastRowCongruence v (r + 1) m) : ℂ)⁻¹ • convolutionAt v (rowKer v m j) φ + 0 := by
      funext g; simp [act_one, hμ _ (fix_of fx g), convolutionAt]
    have := (T (vol (lastRowCongruence v (r + 1) m) : ℂ)⁻¹ _ _ ((A.keep φ h).2.2.2 v _ st) T0.1).2
    rw [← e, T0.2, add_zero, norm_inv, Complex.norm_real, Real.norm_of_nonneg V0.le] at this
    refine this.trans ((mul_le_mul ((inv_le_iff_one_le_mul₀' V0).2 V1) (hB σ φ h) (Real.sqrt_nonneg _) (pow_pos (q0 v) _).le).trans_eq (by ring))

theorem all (L : St_local) (H : HilbertPeterssonConvolutionStatement) (Cl : St_class) {c : ℕ → ℂ} (hc : ∀ i, ‖c i‖ = 1) (K : ∀ i, KvApi r v c i) {m : ℕ} {B : ℝ} (B0 : 0 ≤ B) {ρ : ℕ → AdicGeneralLinear v (r + 1) →₀ ℂ}
    (hρ : ∀ j, Good m j (fun y => if IsIntegralAt₂ y then 1 else 0) B (ρ j)) (i : ℕ) : ∀ e : ℕ, ∃ μ : AdicGeneralLinear v (r + 1) →₀ ℂ, Good m e (kv v c i) (B ^ (i + 1) * (e + 1) ^ i) μ := by
  have hq := q0 v
  induction i with
  | zero =>
    intro e
    rcases e with _ | e
    · refine ⟨ρ 0, (hρ 0).fix, fun W h hW y hy => ?_, by simpa using (hρ 0).le⟩
      rw [(hρ 0).eq W h hW y hy]
      congr 2; funext a
      by_cases d : ordDet a = 0 <;> simp [kv, mem_maximalCompact_iff_ordDet, d]
    · refine ⟨0, fun W _ _ _ _ => by simp [act], fun W _ _ y _ => ?_, fun σ φ _ _ => ?_⟩
      · have : ∀ a : AdicGeneralLinear v r, (if ordDet a = (e + 1 : ℕ) then kv v c 0 a * W (up r.le_succ (y * a)) else 0) = 0 := fun a => by
          split_ifs with d
          · rw [kv, if_neg fun d' => by have := (mem_maximalCompact_iff_ordDet.1 d').2; omega, zero_mul]
          · rfl
        simp only [this, s_haar.int]; simp [act]
      · have : nrm (actAt v 0 φ) = 0 := by simp [nrm, actAt, act]
        have n0 : 0 ≤ nrm φ := Real.sqrt_nonneg _
        rw [this]; positivity
  | succ i ih =>
    intro e
    choose μ hμ using ih
    obtain ⟨ν, hν⟩ : ∃ ν : AdicGeneralLinear v (r + 1) →₀ ℂ, ∀ W g, act ν W g = ∑ j ∈ Finset.range (e + 1), c i ^ j * act (ρ j) (act (μ (e - j)) W) g :=
      exists_conv _ (c i ^ ·) ρ fun j => μ (e - j)
    have fx : ∀ j W, Fix v (.id _) (princ v (r + 1) m) W → Fix v (.id _) (princ v (r + 1) m) (act (μ j) W) := fun j W h k hk => (hμ j).fix W h k (sub_row hk)
    refine ⟨ν, fun W h k hk g => ?_, fun W h hW y hy => ?_, fun σ φ h fφ => ?_⟩
    · rw [hν, hν]
      exact Finset.sum_congr rfl fun j _ => by rw [(hρ j).fix _ (fx _ W h) k hk g]
    · rw [hν, (K i).part e (fun a => W (up r.le_succ (y * a))) ((cont_of L h).comp (cont_up.comp (continuous_const.mul continuous_id))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ≤ e := by simpa [Nat.lt_succ_iff] using hj
      have e1 : (q v ^ ((e : ℝ) * (1 - r / 2)) : ℝ) = q v ^ ((j : ℝ) * (1 - r / 2)) * q v ^ (((e - j : ℕ) : ℝ) * (1 - r / 2)) := by
        rw [← Real.rpow_add hq, Nat.cast_sub hj]; congr 1; ring
      rw [(hρ j).eq _ (fx _ W h) (whittaker_act₂ _ hW) y hy, mul_left_comm _ (c i ^ j), e1, ofReal_mul, mul_assoc, s_haar.int, s_haar.int, ← integral_const_mul (_ : ℂ) fun x => ite (_ ∧ _) _ _]
      congr 3; funext a
      by_cases d : IsIntegralAt₂ a
      · rw [(hμ _).eq W h hW _ (isIntegralAt_mul_of_integral hy d)]
        simp only [d, if_true, one_mul, true_and, mul_ite, mul_zero, mul_assoc]
      · simp [d]
    · have A := (Cl (r + 1) (by omega)).1 σ
      obtain ⟨T, T0⟩ := tri (H (r + 1) (by omega)) A
      have n0 : 0 ≤ nrm φ := Real.sqrt_nonneg _
      have e1 : actAt v ν φ = ∑ j ∈ Finset.range (e + 1), c i ^ j • actAt v (ρ j) (actAt v (μ (e - j)) φ) := by
        funext g
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, act_one _ _ g, hν, act_map]
      have m1 : ∀ j, σ.Has (actAt v (μ j) φ) := fun j => (A.keep φ h).2.1 _
      rw [e1]
      refine (sum_le T T0 _ _ _ fun j _ => (A.keep _ (m1 _)).2.1 _).2.trans ((Finset.sum_le_card_nsmul _ _
        (B ^ (i + 1 + 1) * (e + 1) ^ i * q v ^ (2 * e / 3 : ℝ) * nrm φ) fun j hj => ?_).trans_eq (by simp; ring))
      have hj : j ≤ e := by simpa [Nat.lt_succ_iff] using hj
      have e2 : q v ^ (2 * e / 3 : ℝ) = q v ^ (2 * j / 3 : ℝ) * q v ^ (2 * (e - j : ℕ) / 3 : ℝ) := by
        rw [← Real.rpow_add hq, Nat.cast_sub hj]; congr 1; ring
      rw [norm_pow, hc, one_pow, one_mul, e2]
      refine ((hρ j).le σ _ (m1 _) (fixedAt_actAt_of_local (fx _) fφ)).trans ((mul_le_mul_of_nonneg_left ((hμ _).le σ φ h fφ) (by positivity)).trans ?_)
      calc _ = B ^ (i + 1 + 1) * (((e - j : ℕ) : ℝ) + 1) ^ i * (q v ^ (2 * j / 3 : ℝ) * q v ^ (2 * (e - j : ℕ) / 3 : ℝ)) * nrm φ := by ring
        _ ≤ _ := by gcongr; omega

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open Row GeneralLinearForms GeneralLinearForms.RankinSelbergDefinitions RamanujanSelberg

theorem s_row (L : St_local) (H : HilbertPeterssonConvolutionStatement) (Cl : St_class) (K : GodementJacquetKernelStatement) : St_row := by
  intro r hr v c hc
  have hq := q0 v
  obtain ⟨C, hC⟩ := s_rowNorm L H Cl r hr v
  obtain ⟨C', C1, hC'⟩ := poly_le (r + 1) (div_pos (Real.log_pos (q1 v)) (by norm_num : (0 : ℝ) < 12))
  refine ⟨Real.log ((q v ^ (r + 1) * Real.exp C) ^ (r + 2) * C'), fun m hm j => ?_⟩
  choose ρ hρ using fun j => Row.first L H Cl hm j (hC m hm j)
  obtain ⟨μ, hμ⟩ := all L H Cl hc (K r hr v c) (by positivity) hρ (r + 1) j
  have Hn := H (r + 1) (by omega)
  refine ⟨μ, fun φ au fx => ⟨fixedAt_actAt_of_local hμ.fix fx, fun g hg => ?_, fun σ h => (hμ.le σ φ h fx).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩⟩
  · have w : ∀ ν, whittakerFunction (WhittakerRays.act ν φ) = WhittakerRays.act ν (whittakerFunction φ) := fun ν => (Hn.op _ _ _ (Hn.opAct ν)).whittakerFunctionComm φ au.toBc
    have fw : IsFixedByLocalSet v (princ v (r + 1) m) (whittakerFunction φ) := fun x hx y => by
      have e : WhittakerRays.act (Finsupp.single (finitePlaceEmbedding v x) 1) φ = φ := by funext z; simpa [WhittakerRays.act] using fx x hx z
      have := congrFun (w (Finsupp.single (finitePlaceEmbedding v x) 1)) y
      rw [e] at this
      simpa [WhittakerRays.act] using this.symm
    have := hμ.eq (loc v φ g) (fix_of fw g) (L.wh v r φ g au hg).1 1 (mem_K.1 (one_mem _)).1
    simp only [map_one, one_mul] at this
    exact (this.symm.trans (act_one μ (whittakerFunction φ) g).symm).trans (congrFun (w _) g).symm
  · have e : q v ^ (3 * j / 4 : ℝ) = Real.exp (Real.log (q v) / 12 * j) * q v ^ (2 * j / 3 : ℝ) := by
      rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, ← Real.exp_add]; congr 1; ring
    rw [e, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity), mul_comm C, Real.exp_nat_mul]
    have := (hC' j).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ C1 (show m ≠ 0 by omega)) (by positivity))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)).trans_eq (by ring)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
