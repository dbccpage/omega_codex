import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.CongruenceSubgroupGenerators
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open Filter Topology Complex MeasureTheory
noncomputable section
namespace BaseChangeAndInduction.Cp
def eR (a t : ℝ) : ℂ := cexp (2 * Real.pi * I * (a * t : ℝ))
theorem norm_realExpChar (a t : ℝ) : ‖eR a t‖ = 1 := by
  rw [eR, Complex.norm_exp]; simp
theorem continuous_realExpChar (a : ℝ) : Continuous (eR a) := by unfold eR; fun_prop
def mR (a T : ℝ) : ℂ := (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, eR a t
theorem norm_charMean_le_one {a T : ℝ} (hT : 0 < T) : ‖mR a T‖ ≤ 1 := by
  rw [mR, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 1) (f := eR a)
    fun t _ => (norm_realExpChar a t).le
  rw [sub_zero, abs_of_pos hT, one_mul] at this
  calc T⁻¹ * _ ≤ T⁻¹ * T := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hT.le)
    _ = 1 := inv_mul_cancel₀ hT.ne'
theorem charMean_zero {T : ℝ} (hT : 0 < T) : mR 0 T = 1 := by
  simp [mR, eR, hT.ne']
theorem tendsto_charMean_zero {a : ℝ} (ha : a ≠ 0) : Tendsto (mR a) atTop (𝓝 0) := by
  have hc : (2 * Real.pi * I * a : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [ha, this, I_ne_zero]
  have e : ∀ T, mR a T = (T : ℂ)⁻¹ * ((cexp (2 * Real.pi * I * a * T) - 1) / (2 * Real.pi * I * a)) := fun T => by
    rw [mR]; congr 1
    calc (∫ t in (0 : ℝ)..T, eR a t) = ∫ t in (0 : ℝ)..T, cexp ((2 * Real.pi * I * a) * t) := by
          congr 1; funext t; unfold eR; push_cast; ring_nf
      _ = (cexp ((2 * Real.pi * I * a) * T) - cexp ((2 * Real.pi * I * a) * (0 : ℝ))) / (2 * Real.pi * I * a) :=
          integral_exp_mul_complex hc
      _ = _ := by simp
  rw [show mR a = fun T : ℝ => (T : ℂ)⁻¹ * ((cexp (2 * Real.pi * I * a * T) - 1) / (2 * Real.pi * I * a)) from funext e]
  have hb : ∀ T : ℝ, ‖(cexp (2 * Real.pi * I * a * T) - 1) / (2 * Real.pi * I * a)‖ ≤ 2 / ‖(2 * Real.pi * I * a : ℂ)‖ := fun T => by
    rw [norm_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one, show (2 * Real.pi * I * a * T : ℂ) = ((2 * Real.pi * a * T : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]; norm_num
  have ht : Tendsto (fun T : ℝ => T⁻¹ * (2 / ‖(2 * Real.pi * I * a : ℂ)‖)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖(2 * Real.pi * I * a : ℂ)‖)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  exact mul_le_mul_of_nonneg_left (hb T) (inv_nonneg.2 hT.le)
end BaseChangeAndInduction.Cp
end
end
section
open Filter Topology Complex MeasureTheory
noncomputable section
open scoped Classical
namespace BaseChangeAndInduction.Cp
theorem eR_sub_eq_mul_eR_neg (a b t : ℝ) : eR (a - b) t = eR a t * eR (-b) t := by
  unfold eR; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem bohr {ι : Type} [Countable ι] (c : ι → ℂ) (lam : ι → ℝ) (hinj : Function.Injective lam)
    (hc : Summable fun i => ‖c i‖) (h0 : ∀ t : ℝ, ∑' i, c i * eR (lam i) t = 0) (j : ι) : c j = 0 := by
  have key : ∀ T : ℝ, 0 < T → ∑' i, c i * mR (lam i - lam j) T = 0 := by
    intro T hT
    have hint : ∑' i, ∫ t in (0 : ℝ)..T, c i * eR (lam i - lam j) t =
        ∫ t in (0 : ℝ)..T, ∑' i, c i * eR (lam i - lam j) t := by
      simp only [intervalIntegral.integral_of_le hT.le]
      refine integral_tsum_of_summable_integral_norm (fun i => ?_) ?_
      · exact (Continuous.integrableOn_Ioc (continuous_const.mul (continuous_realExpChar _)))
      · refine (hc.mul_left T).congr fun i => ?_
        simp only [norm_mul, norm_realExpChar, mul_one]
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    have hz : ∀ t : ℝ, ∑' i, c i * eR (lam i - lam j) t = 0 := fun t => by
      simp only [eR_sub_eq_mul_eR_neg, ← mul_assoc]
      rw [tsum_mul_right, h0 t, zero_mul]
    calc ∑' i, c i * mR (lam i - lam j) T = ∑' i, (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, c i * eR (lam i - lam j) t :=
          tsum_congr fun i => by rw [mR, intervalIntegral.integral_const_mul]; ring
      _ = 0 := by rw [tsum_mul_left, hint]; simp [hz]
  have lim : Tendsto (fun T => ∑' i, c i * mR (lam i - lam j) T) atTop (𝓝 (∑' i, if i = j then c i else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hc (fun i => ?_) ?_
    · by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with T hT
        rw [sub_self, charMean_zero hT, mul_one]
      · rw [if_neg hij, ← mul_zero (c i)]
        exact tendsto_const_nhds.mul (tendsto_charMean_zero (sub_ne_zero.2 fun e => hij (hinj e)))
    · filter_upwards [eventually_gt_atTop 0] with T hT i
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_charMean_le_one hT)
  rw [tsum_ite_eq] at lim
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (key T hT).symm
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
def MemLocalCongruenceSubgroup (u : AutomorphicTensorProduct.Pl k) (r : ℕ) (h : GL (Fin 2) (AdelicSymplecticBasics.Fv k u)) : Prop :=
  ‖h.val 0 0‖ = 1 ∧ ‖h.val 0 1‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) ∧ ‖h.val 1 0‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) ∧
    ‖h.val 1 1 - 1‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ))
theorem ev_alg (u : AutomorphicTensorProduct.Pl k) (q : k) : ev u (algebraMap k (FiniteAdeles₄ k) q) = AdelicSymplecticBasics.toV u q := rfl
theorem inCongruenceSubgroup_iff_local {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} (g : UnitaryConverseTheorem.GLFiniteAdeles k 2) :
    InCongruenceSubgroup S r g ↔ ∀ u ∈ S, MemLocalCongruenceSubgroup u r (Matrix.GeneralLinearGroup.map (ev u) g) := by
  unfold InCongruenceSubgroup MemLocalCongruenceSubgroup
  simp only [vle_iff]
theorem rationalPoint_localCongruence_iff (u : AutomorphicTensorProduct.Pl k) (r : ℕ) (γ : GL (Fin 2) k) :
    MemLocalCongruenceSubgroup u r (Matrix.GeneralLinearGroup.map (ev u) (rationalToAdelicGL₄ k (Fin 2) γ).2) ↔
      ‖AdelicSymplecticBasics.toV u (γ.val 0 0)‖ = 1 ∧ ‖AdelicSymplecticBasics.toV u (γ.val 0 1)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) ∧
        ‖AdelicSymplecticBasics.toV u (γ.val 1 0)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) ∧ ‖AdelicSymplecticBasics.toV u (γ.val 1 1 - 1)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := by
  unfold MemLocalCongruenceSubgroup
  simp only [map_sub, map_one]
  rfl
theorem inCongruenceSubgroup_rational_iff_entries {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} (γ : GL (Fin 2) k) :
    InCongruenceSubgroup S r (rationalToAdelicGL₄ k (Fin 2) γ).2 ↔ HasCongruenceEntries S r γ := by
  rw [inCongruenceSubgroup_iff_local]; exact forall₂_congr fun u _ => rationalPoint_localCongruence_iff u r γ
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem norm_entry_one_one_eq_one_of_KP {u : AutomorphicTensorProduct.Pl k} {r : ℕ} (hr : 1 ≤ r) {h : GL (Fin 2) (AdelicSymplecticBasics.Fv k u)} (hh : MemLocalCongruenceSubgroup u r h) : ‖h.val 1 1‖ = 1 := by
  have := n1 (x := (1 : AdelicSymplecticBasics.Fv k u)) (y := h.val 1 1 - 1) norm_one (hh.2.2.2.trans_lt (qr_lt u hr))
  rwa [add_sub_cancel] at this
theorem KP_mul_of_KP {u : AutomorphicTensorProduct.Pl k} {r : ℕ} (hr : 1 ≤ r) {h h' : GL (Fin 2) (AdelicSymplecticBasics.Fv k u)} (hh : MemLocalCongruenceSubgroup u r h)
    (hh' : MemLocalCongruenceSubgroup u r h') : MemLocalCongruenceSubgroup u r (h * h') := by
  obtain ⟨a1, b1, c1, e1⟩ := hh
  obtain ⟨a2, b2, c2, e2⟩ := hh'
  have q1 := qr_le u r
  have q0 : (0 : ℝ) ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).le
  have E1 := norm_entry_one_one_eq_one_of_KP hr ⟨a1, b1, c1, e1⟩
  have E2 := norm_entry_one_one_eq_one_of_KP hr ⟨a2, b2, c2, e2⟩
  simp only [MemLocalCongruenceSubgroup, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨n1 (by rw [norm_mul, a1, a2, one_mul]) ?_, SymplecticTransfer.norm_add_le_of_le_local ?_ ?_, SymplecticTransfer.norm_add_le_of_le_local ?_ ?_, ?_⟩
  · rw [norm_mul]; exact (mul_le_mul b1 (c2.trans q1) (norm_nonneg _) q0).trans_lt (by rw [mul_one]; exact qr_lt u hr)
  · rw [norm_mul, a1, one_mul]; exact b2
  · rw [norm_mul, E2, mul_one]; exact b1
  · rw [norm_mul, a2, mul_one]; exact c1
  · rw [norm_mul, E1, one_mul]; exact c2
  · have : h.val 1 0 * h'.val 0 1 + h.val 1 1 * h'.val 1 1 - 1 =
        h.val 1 0 * h'.val 0 1 + ((h.val 1 1 - 1) * h'.val 1 1 + (h'.val 1 1 - 1)) := by ring
    rw [this]
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ (SymplecticTransfer.norm_add_le_of_le_local ?_ e2)
    · rw [norm_mul]; exact (mul_le_mul (c1.trans q1) b2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_mul, E2, mul_one]; exact e1
theorem KP_inv_of_KP {u : AutomorphicTensorProduct.Pl k} {r : ℕ} (hr : 1 ≤ r) {h : GL (Fin 2) (AdelicSymplecticBasics.Fv k u)} (hh : MemLocalCongruenceSubgroup u r h) :
    MemLocalCongruenceSubgroup u r h⁻¹ := by
  obtain ⟨a1, b1, c1, e1⟩ := hh
  have q1 := qr_le u r
  have q0 : (0 : ℝ) ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).le
  have E1 := norm_entry_one_one_eq_one_of_KP hr ⟨a1, b1, c1, e1⟩
  have hbc : ‖h.val 0 1 * h.val 1 0‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := by
    rw [norm_mul]; exact (mul_le_mul b1 (c1.trans q1) (norm_nonneg _) q0).trans_eq (mul_one _)
  have hD : ‖h.val.det‖ = 1 := by
    rw [Matrix.det_fin_two, sub_eq_add_neg]
    exact n1 (by rw [norm_mul, a1, E1, one_mul]) (by rw [norm_neg]; exact hbc.trans_lt (qr_lt u hr))
  have hD0 : h.val.det ≠ 0 := fun h0 => by rw [h0, norm_zero] at hD; exact zero_ne_one hD
  have hi : (h⁻¹).val = h.val.det⁻¹ • !![h.val 1 1, -h.val 0 1; -h.val 1 0, h.val 0 0] := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  simp only [MemLocalCongruenceSubgroup, hi, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Matrix.head_cons]
  refine ⟨by rw [norm_mul, norm_inv, hD, E1, inv_one, one_mul], by rw [norm_mul, norm_inv, hD, inv_one, one_mul, norm_neg]; exact b1,
    by rw [norm_mul, norm_inv, hD, inv_one, one_mul, norm_neg]; exact c1, ?_⟩
  have : h.val.det⁻¹ * h.val 0 0 - 1 = (-(h.val 0 0 * (h.val 1 1 - 1)) + h.val 0 1 * h.val 1 0) * h.val.det⁻¹ := by
    rw [Matrix.det_fin_two] at hD0 ⊢; field_simp; ring
  rw [this, norm_mul, norm_inv, hD, inv_one, mul_one]
  exact SymplecticTransfer.norm_add_le_of_le_local (by rw [norm_neg, norm_mul, a1, one_mul]; exact e1) hbc
theorem inCongruenceSubgroup_mul_inv {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} (hr : 1 ≤ r) {x y : UnitaryConverseTheorem.GLFiniteAdeles k 2} (hx : InCongruenceSubgroup S r x) (hy : InCongruenceSubgroup S r y) :
    InCongruenceSubgroup S r (x * y⁻¹) := by
  rw [inCongruenceSubgroup_iff_local] at hx hy ⊢
  intro u hu
  rw [map_mul, map_inv]
  exact KP_mul_of_KP hr (hx u hu) (KP_inv_of_KP hr (hy u hu))
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
def LowAt (D : Dat k) (r : ℕ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) : Prop :=
  ∀ c : k, InP D.S r c → ∀ g, U D ξ (rationalToAdelicGL₄ k (Fin 2) (lowerUnipotentGL2₂ c) * g) = U D ξ g
def WAt (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) : Prop := ∀ g : UnitaryConverseTheorem.GLFiniteAdeles k 2, ∃ γ : GL (Fin 2) k, InCongruenceSubgroup S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * g)
theorem U_gam (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (γ : GL (Fin 2) k) (hγ : InCongruenceSubgroup D.S r (rationalToAdelicGL₄ k (Fin 2) γ).2) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) γ * g) = U D ξ g :=
  inv_gen hr D.ne (U D ξ) (fun b hb => whittakerSeries_upperUnipotent D hξ b hb) hL (fun a ha hu => whittakerSeries_diagOne D ξ a ha hu) γ
    ((inCongruenceSubgroup_rational_iff_entries γ).1 hγ) g
theorem phi_eq (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (γ : GL (Fin 2) k) (g : G2 k) (hγ : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) :
    Phi D r ξ g = U D ξ ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2
  have h0 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g).2 :=
    Classical.epsilon_spec (p := fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) ⟨γ, hγ⟩
  have e : (rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g = rationalToAdelicGL₄ k (Fin 2) (γ0⁻¹ * γ) * ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g) := by
    rw [map_mul, map_inv]; group
  have hd : InCongruenceSubgroup D.S r (rationalToAdelicGL₄ k (Fin 2) (γ0⁻¹ * γ)).2 := by
    have := inCongruenceSubgroup_mul_inv hr h0 hγ
    convert this using 1
    rw [map_mul, map_inv]
    simp only [Prod.snd_mul, Prod.snd_inv, mul_inv_rev, inv_inv]
    group
  show U D ξ ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g) = _
  rw [e, U_gam D hξ hr hL _ hd]
theorem automorphicExtension_eq_whittakerSeries (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (g : G2 k) (hg : InCongruenceSubgroup D.S r g.2) : Phi D r ξ g = U D ξ g := by
  rw [phi_eq D hξ hr hL 1 g (by simpa using hg), map_one, inv_one, one_mul]
theorem inCongruenceSubgroup_rational_inv_mul_iff (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) (γ : GL (Fin 2) k) (g : G2 k) :
    InCongruenceSubgroup S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2 ↔ InCongruenceSubgroup S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * g.2) := Iff.rfl
theorem phi_rat (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hW : WAt D.S r) (η : GL (Fin 2) k) (g : G2 k) : Phi D r ξ (rationalToAdelicGL₄ k (Fin 2) η * g) = Phi D r ξ g := by
  obtain ⟨γ, hγ⟩ := hW g.2
  have e : (rationalToAdelicGL₄ k (Fin 2) (η * γ))⁻¹ * (rationalToAdelicGL₄ k (Fin 2) η * g) = (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g := by
    rw [map_mul]; group
  rw [phi_eq D hξ hr hL γ g hγ, phi_eq D hξ hr hL (η * γ) _ (by rw [e]; exact hγ), e]
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem whittakerSeries_rightTranslate₄ (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (x : G2 k) :
    U D (SymplecticTransfer.rt h ξ) x = U D ξ (x * ((1, h) : G2 k)) := by
  unfold U GlobalWhittakerFunction
  refine tsum_congr fun a => ?_
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, mul_one, mul_assoc]
theorem inCongruenceSubgroup_mul_awayFromS {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} {x : UnitaryConverseTheorem.GLFiniteAdeles k 2} (hx : InCongruenceSubgroup S r x) {h : UnitaryConverseTheorem.GLFiniteAdeles k 2}
    (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S 2) : InCongruenceSubgroup S r (x * h) := by
  rw [inCongruenceSubgroup_iff_local] at hx ⊢
  intro u hu
  have : Matrix.GeneralLinearGroup.map (ev u) h = 1 := by
    have := (Subgroup.mem_iInf.1 hh u); rw [Subgroup.mem_iInf] at this; exact this hu
  rw [map_mul, this, mul_one]; exact hx u hu
theorem automorphicExtension_rightTranslate (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hW : WAt D.S r) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S 2) (g : G2 k) :
    Phi D r (SymplecticTransfer.rt h ξ) g = Phi D r ξ (g * ((1, h) : G2 k)) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2
  have h0 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g).2 := by
    obtain ⟨γ, hγ⟩ := hW g.2
    exact Classical.epsilon_spec (p := fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) ⟨γ, hγ⟩
  have h1 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * (g * ((1, h) : G2 k))).2 := by
    rw [← mul_assoc, Prod.snd_mul]; exact inCongruenceSubgroup_mul_awayFromS h0 hh
  show U D (SymplecticTransfer.rt h ξ) ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g) = _
  rw [whittakerSeries_rightTranslate₄, phi_eq D hξ hr hL γ0 _ h1, mul_assoc]
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem exists_eps {ι : Type} (S : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 < c i) : ∃ ε > 0, ∀ i ∈ S, ε ≤ c i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨min ε (c a), lt_min hε (hc a), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)
variable {k : Fld} [NumberField k]
theorem approx1 (S : Finset (AutomorphicTensorProduct.Pl k)) (y : ∀ u : AutomorphicTensorProduct.Pl k, AdelicSymplecticBasics.Fv k u) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : k, ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u m - y u‖ ≤ ε := by
  obtain ⟨q, h1, -⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun u => if u ∈ S then y u else 0)
    ((S.finite_toSet).subset fun u hu => by
      by_contra e; apply hu; show ‖(if u ∈ S then y u else 0)‖ ≤ 1; rw [if_neg (by simpa using e)]; simp) S hε
  exact ⟨q, fun u hu => by have := h1 u hu; rwa [if_pos hu, norm_sub_rev] at this⟩
theorem ent_bd {u : AutomorphicTensorProduct.Pl k} (A E : Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv k u)) {B ε : ℝ} (hB : ∀ i j, ‖A i j‖ ≤ B)
    (hE : ∀ i j, ‖E i j‖ ≤ ε) (hB0 : 0 ≤ B) (i j : Fin 2) : ‖(A * E) i j‖ ≤ B * ε := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact SymplecticTransfer.norm_add_le_of_le_local (by rw [norm_mul]; exact mul_le_mul (hB _ _) (hE _ _) (norm_nonneg _) hB0)
    (by rw [norm_mul]; exact mul_le_mul (hB _ _) (hE _ _) (norm_nonneg _) hB0)
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem KP_of_norm_sub_one_le {u : AutomorphicTensorProduct.Pl k} {r : ℕ} (hr : 1 ≤ r) (N : GL (Fin 2) (AdelicSymplecticBasics.Fv k u)) (F : Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv k u))
    (hN : N.val = 1 + F) (hF : ∀ i j, ‖F i j‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ))) : MemLocalCongruenceSubgroup u r N := by
  rw [MemLocalCongruenceSubgroup, hN]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_sub_cancel_left]
  exact ⟨n1 norm_one ((hF 0 0).trans_lt (qr_lt u hr)), hF 0 1, hF 1 0, hF 1 1⟩
theorem det_small {u : AutomorphicTensorProduct.Pl k} {r : ℕ} (hr : 1 ≤ r) (F : Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv k u))
    (hF : ∀ i j, ‖F i j‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ))) : (1 + F).det ≠ 0 := by
  intro h0
  have hlt : ∀ i j, ‖F i j‖ < 1 := fun i j => (hF i j).trans_lt (qr_lt u hr)
  have e : (1 + F).det = (1 + F 0 0) * (1 + F 1 1) + -(F 0 1 * F 1 0) := by
    rw [Matrix.det_fin_two]; simp [Matrix.one_apply]; ring
  have h1 : ‖(1 + F 0 0) * (1 + F 1 1)‖ = 1 := by rw [norm_mul, n1 (x := (1 : AdelicSymplecticBasics.Fv k u)) norm_one (hlt 0 0), n1 (x := (1 : AdelicSymplecticBasics.Fv k u)) norm_one (hlt 1 1), one_mul]
  have h2 : ‖-(F 0 1 * F 1 0)‖ < 1 := by
    rw [norm_neg, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hlt 0 1) (hlt 1 0).le
  have := n1 h1 h2
  rw [← e, h0, norm_zero] at this
  exact zero_ne_one this
theorem map_eval_rationalPoint (u : AutomorphicTensorProduct.Pl k) (γ : GL (Fin 2) k) :
    Matrix.GeneralLinearGroup.map (ev u) (rationalToAdelicGL₄ k (Fin 2) γ).2 = Matrix.GeneralLinearGroup.map (AdelicSymplecticBasics.toV u) γ := by
  apply Units.ext; rfl
theorem wAt {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} (hr : 1 ≤ r) : WAt S r := by
  intro g
  set h : ∀ u : AutomorphicTensorProduct.Pl k, GL (Fin 2) (AdelicSymplecticBasics.Fv k u) := fun u => Matrix.GeneralLinearGroup.map (ev u) g
  set B : AutomorphicTensorProduct.Pl k → ℝ := fun u => 1 + ∑ i, ∑ j, ‖((h u)⁻¹).val i j‖
  have hB0 : ∀ u, 0 < B u := fun u => by positivity
  have hB : ∀ u i j, ‖((h u)⁻¹).val i j‖ ≤ B u := fun u i j => by
    have : ‖((h u)⁻¹).val i j‖ ≤ ∑ i, ∑ j, ‖((h u)⁻¹).val i j‖ :=
      (Finset.single_le_sum (f := fun j => ‖((h u)⁻¹).val i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ‖((h u)⁻¹).val i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))
    simp only [B]; linarith
  obtain ⟨ε, hε, hεc⟩ := exists_eps S (fun u => SymplecticTransfer.qv u ^ (-(r : ℤ)) / B u)
    (fun u => div_pos (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _) (hB0 u))
  choose m hm using fun i j : Fin 2 => approx1 S (fun u => (h u).val i j) hε
  set M : Matrix (Fin 2) (Fin 2) k := Matrix.of m
  have loc : ∀ u ∈ S, ∃ F : Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv k u), ((h u)⁻¹).val * M.map (AdelicSymplecticBasics.toV u) = 1 + F ∧
      ∀ i j, ‖F i j‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := fun u hu => by
    set E := M.map (AdelicSymplecticBasics.toV u) - (h u).val
    have hE : ∀ i j, ‖E i j‖ ≤ ε := fun i j => by
      simp only [E, Matrix.sub_apply, Matrix.map_apply, M, Matrix.of_apply]; exact hm i j u hu
    refine ⟨((h u)⁻¹).val * E, ?_, fun i j => ?_⟩
    · rw [show M.map (AdelicSymplecticBasics.toV u) = (h u).val + E by simp [E], Matrix.mul_add, Units.inv_mul]
    · refine (ent_bd _ _ (hB u) hE (hB0 u).le i j).trans ?_
      have := hεc u hu
      rw [le_div_iff₀ (hB0 u)] at this
      linarith [mul_comm (B u) ε]
  by_cases hS : S.Nonempty
  swap
  · exact ⟨1, fun u hu => absurd ⟨u, hu⟩ hS⟩
  obtain ⟨u0, hu0⟩ := hS
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨F, hF, hFb⟩ := loc u0 hu0
    have e1 : M.map (AdelicSymplecticBasics.toV u0) = (h u0).val * (1 + F) := by rw [← hF, ← mul_assoc, Units.mul_inv, one_mul]
    have e2 : (M.map (AdelicSymplecticBasics.toV u0)).det = AdelicSymplecticBasics.toV u0 M.det := (RingHom.map_det _ _).symm
    rw [h0, map_zero, e1, Matrix.det_mul] at e2
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 (h u0).isUnit).ne_zero (det_small hr F hFb) e2
  refine ⟨toGL M, (inCongruenceSubgroup_iff_local _).2 fun u hu => ?_⟩
  obtain ⟨F, hF, hFb⟩ := loc u hu
  have hv : (Matrix.GeneralLinearGroup.map (AdelicSymplecticBasics.toV u) (toGL M)).val = M.map (AdelicSymplecticBasics.toV u) := by
    rw [show (Matrix.GeneralLinearGroup.map (AdelicSymplecticBasics.toV u) (toGL M)).val = (toGL M).val.map (AdelicSymplecticBasics.toV u) from rfl,
      tv hdet]
  set N : GL (Fin 2) (AdelicSymplecticBasics.Fv k u) := (h u)⁻¹ * Matrix.GeneralLinearGroup.map (AdelicSymplecticBasics.toV u) (toGL M)
  have hN : N.val = 1 + F := by rw [Units.val_mul, hv, hF]
  have e : Matrix.GeneralLinearGroup.map (ev u) ((rationalToAdelicGL₄ k (Fin 2) (toGL M))⁻¹.2 * g) = N⁻¹ := by
    rw [map_mul, Prod.snd_inv, map_inv, map_eval_rationalPoint]
    simp only [N, mul_inv_rev, inv_inv, h]
  rw [e]; exact KP_inv_of_KP hr (KP_of_norm_sub_one_le hr N F hN hFb)
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
variable {k : Fld} [NumberField k]
theorem ent_le (a : G2 k) (i j : Fin 2) : ‖((jG a).val i j).1‖ ≤ UnitaryConverseTheorem.nI a :=
  (norm_le_pi_norm (fun j => ((jG a).val i j).1) j).trans (norm_le_pi_norm (fun i j => ((jG a).val i j).1) i)
theorem archNorm_nonneg₂ (a : G2 k) : 0 ≤ UnitaryConverseTheorem.nI a := norm_nonneg _
theorem archNorm_mul_le₂ (x a : G2 k) : UnitaryConverseTheorem.nI (x * a) ≤ 2 * UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a := by
  have h0 : 0 ≤ 2 * UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a := mul_nonneg (mul_nonneg zero_le_two (archNorm_nonneg₂ x)) (archNorm_nonneg₂ a)
  refine pi_norm_le_iff_of_nonneg h0 |>.2 fun i => pi_norm_le_iff_of_nonneg h0 |>.2 fun j => ?_
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Prod.fst_add, Prod.fst_mul, Prod.fst_mul]
  calc _ ≤ ‖((jG x).val i 0).1‖ * ‖((jG a).val 0 j).1‖ + ‖((jG x).val i 1).1‖ * ‖((jG a).val 1 j).1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a + UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a := add_le_add
        (mul_le_mul (ent_le x i 0) (ent_le a 0 j) (norm_nonneg _) (archNorm_nonneg₂ x))
        (mul_le_mul (ent_le x i 1) (ent_le a 1 j) (norm_nonneg _) (archNorm_nonneg₂ x))
    _ = _ := by ring
theorem hI_mul (x a : G2 k) : UnitaryConverseTheorem.hI (x * a) ≤ (1 + 2 * UnitaryConverseTheorem.nI x + 2 * UnitaryConverseTheorem.nI x⁻¹) * UnitaryConverseTheorem.hI a := by
  have h1 := archNorm_mul_le₂ x a
  have h2 := archNorm_mul_le₂ a⁻¹ x⁻¹
  rw [← mul_inv_rev] at h2
  have := archNorm_nonneg₂ x; have := archNorm_nonneg₂ x⁻¹; have := archNorm_nonneg₂ a; have := archNorm_nonneg₂ a⁻¹
  unfold UnitaryConverseTheorem.hI
  nlinarith
theorem hI_ge (a : G2 k) : 1 ≤ UnitaryConverseTheorem.hI a := by
  unfold UnitaryConverseTheorem.hI; have := archNorm_nonneg₂ a; have := archNorm_nonneg₂ a⁻¹; linarith
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex Topology Metric
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem cont_ent {u : AutomorphicTensorProduct.Pl k} (i j : Fin 2) : Continuous fun N : GL (Fin 2) (AdelicSymplecticBasics.Fv k u) => N.val i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv k u))))
theorem isOpen_localCongruence (u : AutomorphicTensorProduct.Pl k) (r : ℕ) : IsOpen {N : GL (Fin 2) (AdelicSymplecticBasics.Fv k u) | MemLocalCongruenceSubgroup u r N} := by
  have q0 : SymplecticTransfer.qv u ^ (-(r : ℤ)) ≠ 0 := (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).ne'
  have o1 := (IsUltrametricDist.isOpen_sphere (x := (0 : AdelicSymplecticBasics.Fv k u)) one_ne_zero).preimage (cont_ent (u := u) 0 0)
  have o2 := (IsUltrametricDist.isOpen_closedBall (0 : AdelicSymplecticBasics.Fv k u) q0).preimage (cont_ent (u := u) 0 1)
  have o3 := (IsUltrametricDist.isOpen_closedBall (0 : AdelicSymplecticBasics.Fv k u) q0).preimage (cont_ent (u := u) 1 0)
  have o4 := (IsUltrametricDist.isOpen_closedBall (1 : AdelicSymplecticBasics.Fv k u) q0).preimage (cont_ent (u := u) 1 1)
  convert o1.inter (o2.inter (o3.inter o4)) using 1
  ext N
  simp [MemLocalCongruenceSubgroup, dist_eq_norm]
theorem isOpen_inCongruenceSubgroup (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) : IsOpen {x : UnitaryConverseTheorem.GLFiniteAdeles k 2 | InCongruenceSubgroup S r x} := by
  have : {x : UnitaryConverseTheorem.GLFiniteAdeles k 2 | InCongruenceSubgroup S r x} = ⋂ u ∈ S, (AutomorphicRepresentationsGL.Loc.cp (ι := Fin 2) u) ⁻¹' {N | MemLocalCongruenceSubgroup u r N} := by
    ext x; simp only [Set.mem_setOf_eq, inCongruenceSubgroup_iff_local, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isOpen_biInter_finset fun u _ => (isOpen_localCongruence u r).preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ u)
theorem phi_cont (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hU : Continuous (U D ξ)) : Continuous (Phi D r ξ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨γ, hγ⟩ := wAt (S := D.S) hr g0.2
  have hc : Continuous fun g : G2 k => (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g := continuous_const.mul continuous_id
  have hO : {g : G2 k | InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2} ∈ 𝓝 g0 :=
    ((isOpen_inCongruenceSubgroup D.S r).preimage (continuous_snd.comp hc)).mem_nhds hγ
  refine ((hU.comp hc).continuousAt).congr ?_
  filter_upwards [hO] with g hg
  exact (phi_eq D hξ hr hL γ g hg).symm
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem moderateGrowth_automorphicExtension (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Phi D r ξ) := by
  intro Ω hΩ
  have hopen : ∀ γ : GL (Fin 2) k, IsOpen {x : UnitaryConverseTheorem.GLFiniteAdeles k 2 | InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * x)} := fun γ =>
    (isOpen_inCongruenceSubgroup D.S r).preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover _ hopen fun x _ => Set.mem_iUnion.2 (wAt (S := D.S) hr x)
  have hb : ∀ γ : GL (Fin 2) k, ∃ C A : ℝ, ∀ b : G2 k, b.2 ∈ (fun x => (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * x) '' Ω →
      ‖U D ξ b‖ ≤ C * UnitaryConverseTheorem.hI b ^ A := fun γ => hM _ (hΩ.image (continuous_const.mul continuous_id))
  choose C A hCA using hb
  set c : GL (Fin 2) k → ℝ := fun γ => 1 + 2 * UnitaryConverseTheorem.nI (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ + 2 * UnitaryConverseTheorem.nI ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹)⁻¹
  have hc1 : ∀ γ, 1 ≤ c γ := fun γ => by
    have := archNorm_nonneg₂ (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹; have := archNorm_nonneg₂ ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹)⁻¹; simp only [c]; linarith
  set A' : ℝ := ∑ γ ∈ t, |A γ|
  refine ⟨∑ γ ∈ t, |C γ| * c γ ^ |A γ|, A', fun a ha => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ ∈ t, InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * a.2) := by
    have := ht ha; simp only [Set.mem_iUnion] at this; obtain ⟨γ, hγt, h⟩ := this; exact ⟨γ, hγt, h⟩
  set b := (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * a
  have hΦ : Phi D r ξ a = U D ξ b := phi_eq D hξ hr hL γ a hγ
  have hbI : UnitaryConverseTheorem.hI b ≤ c γ * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := hI_ge b
  have ha1 := hI_ge a
  have hU := hCA γ b ⟨a.2, ha, rfl⟩
  rw [hΦ]
  calc ‖U D ξ b‖ ≤ C γ * UnitaryConverseTheorem.hI b ^ A γ := hU
    _ ≤ |C γ| * UnitaryConverseTheorem.hI b ^ |A γ| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C γ| * (c γ * UnitaryConverseTheorem.hI a) ^ |A γ| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hbI (abs_nonneg _)) (abs_nonneg _)
    _ = |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ |A γ| := by
        rw [Real.mul_rpow (by linarith [hc1 γ]) (by linarith), mul_assoc]
    _ ≤ |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (Finset.single_le_sum (f := fun γ => |A γ|) (fun _ _ => abs_nonneg _) hγt))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _))
    _ ≤ (∑ γ ∈ t, |C γ| * c γ ^ |A γ|) * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun γ => |C γ| * c γ ^ |A γ|)
          (fun γ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _)) hγt)
        (Real.rpow_nonneg (by linarith) _)
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem rightTranslate_mem_whittaker {v : AutomorphicTensorProduct.Pl k} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) (ψ : AddChar (AdelicSymplecticBasics.Fv k v) Circle) (h : AutomorphicComparison.GLv (Fin 2) v)
    {W} (hW : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ) : SymplecticTransfer.rt h W ∈ AutomorphicRepresentationsGL.Wh ρ ψ := by
  obtain ⟨Λ, hΛ, y, rfl⟩ := hW
  refine ⟨Λ, hΛ, ρ.π h y, funext fun g => ?_⟩
  simp only [SymplecticTransfer.rightTranslate_apply₂, map_mul, Module.End.mul_apply]
theorem whittakerSpan_rightInvariant {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) (v : SymplecticTransfer.Pf k S) : SymplecticTransfer.IsRightInvariantSpace (WhittakerSpan φ v) := fun h W hW => by
  induction hW using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (rightTranslate_mem_whittaker _ _ h hx)
  | zero => exact (show SymplecticTransfer.rt h (0 : AutomorphicComparison.GLv (Fin 2) v.1 → ℂ) = 0 from rfl) ▸ zero_mem _
  | add x y _ _ a b => exact (show SymplecticTransfer.rt h (x + y) = SymplecticTransfer.rt h x + SymplecticTransfer.rt h y from rfl) ▸ add_mem a b
  | smul c x _ a => exact (show SymplecticTransfer.rt h (c • x) = c • SymplecticTransfer.rt h x from rfl) ▸ Submodule.smul_mem _ c a
theorem rightTranslate_mem_finiteTensor {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan φ)) :
    SymplecticTransfer.rt h ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan φ) :=
  UnitaryConverseTheorem.Pif_ind (p := fun ξ => SymplecticTransfer.rt h ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan φ))
    (fun W hW => by
      rw [UnitaryConverseTheorem.rightTranslate_productOutside]
      exact UnitaryConverseTheorem.Pure.mem (P := WhittakerSpan φ) ⟨fun v => whittakerSpan_rightInvariant φ v _ _ (hW.1 v), UnitaryConverseTheorem.eventually_spherical_rightTranslate hW.2 h⟩)
    (zero_mem _) (fun _ _ _ _ a b => add_mem a b) (fun c _ _ a => Submodule.smul_mem _ c a) hξ
theorem globalWhittakerFunction_add (D : Dat k) (ξ η : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : GlobalWhittakerFunction D (ξ + η) g = GlobalWhittakerFunction D ξ g + GlobalWhittakerFunction D η g := by
  simp only [GlobalWhittakerFunction, Pi.add_apply, mul_add]
theorem globalWhittakerFunction_smul (D : Dat k) (c : ℂ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : GlobalWhittakerFunction D (c • ξ) g = c * GlobalWhittakerFunction D ξ g := by
  simp only [GlobalWhittakerFunction, Pi.smul_apply, smul_eq_mul]; ring
theorem automorphicFamily_of_convergence_of_invariance (hA : WhittakerSeriesConverges) (hB : WhittakerSeriesLowerUnipotentInvariant) : ExtensionIsAutomorphicFamily := by
  intro k _ D
  obtain ⟨r₀, hr₀⟩ := hB k D
  refine ⟨max r₀ 1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hL : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), LowAt D r ξ := fun ξ hξ => hr₀ r (le_trans (le_max_left _ _) hr) ξ hξ
  have hsum : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ g, Summable fun a : SU D.S => GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) :=
    fun ξ hξ g => Summable.of_norm ((hA k D ξ hξ).1 g)
  have hUadd : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ η ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ g, U D (ξ + η) g = U D ξ g + U D η g :=
    fun ξ hξ η hη g => by
      unfold U; simp only [globalWhittakerFunction_add]; exact (hsum ξ hξ g).tsum_add (hsum η hη g)
  have hUsmul : ∀ (c : ℂ) ξ g, U D (c • ξ) g = c * U D ξ g := fun c ξ g => by
    unfold U; simp only [globalWhittakerFunction_smul]; exact tsum_mul_left
  let L : UnitaryConverseTheorem.Pif (WhittakerSpan D.φ) →ₗ[ℂ] (G2 k → ℂ) :=
    { toFun := fun ξ => Phi D r ξ.1
      map_add' := fun ξ η => funext fun g => hUadd ξ.1 ξ.2 η.1 η.2 _
      map_smul' := fun c ξ => funext fun g => hUsmul c ξ.1 _ }
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend L
  have hΨξ : ∀ ξ (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)), Ψ ξ = Phi D r ξ := fun ξ hξ =>
    congrArg (fun f => f ⟨ξ, hξ⟩) hΨ
  refine ⟨Ψ, fun ξ hξ => ?_⟩
  have hW := wAt (S := D.S) hr1
  rw [hΨξ ξ hξ]
  refine ⟨phi_cont D hξ hr1 (hL ξ hξ) (hA k D ξ hξ).2.1, moderateGrowth_automorphicExtension D hξ hr1 (hL ξ hξ) (hA k D ξ hξ).2.2,
    fun γ a => phi_rat D hξ hr1 (hL ξ hξ) hW γ a, fun h hh => ?_, fun g hg => automorphicExtension_eq_whittakerSeries D hξ hr1 (hL ξ hξ) g hg⟩
  rw [hΨξ _ (rightTranslate_mem_finiteTensor D.φ h hξ)]
  funext g
  rw [automorphicExtension_rightTranslate D hξ hr1 (hL ξ hξ) hW h hh g, SymplecticTransfer.rightTranslate_apply₂]
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem d_n {F : Type} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    toGL !![a, 0; 0, 1] * toGL !![(1 : F), b; 0, 1] = toGL !![(1 : F), a * b; 0, 1] * toGL !![a, 0; 0, 1] := by
  apply Units.ext
  simp only [Units.val_mul, tvF (show !![a, 0; 0, (1 : F)].det ≠ 0 by simp [Matrix.det_fin_two_of, ha]),
    tvF (show !![(1 : F), b; 0, 1].det ≠ 0 by simp [Matrix.det_fin_two_of]),
    tvF (show !![(1 : F), a * b; 0, 1].det ≠ 0 by simp [Matrix.det_fin_two_of])]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
variable {k : Fld} [NumberField k]
theorem map_diagOne {F : Type} [Field F] (f : k →+* F) {a : k} (ha : a ≠ 0) :
    Matrix.GeneralLinearGroup.map f (dk1 a) = toGL !![f a, 0; 0, 1] := by
  apply Units.ext
  rw [tvF (by simp [Matrix.det_fin_two_of, ha])]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, diagOne_val ha]
def gt (x : (RP k → ℝ) × (CP k → ℂ)) (t : ℝ) : G2 k :=
  ((fun w => toGL !![(1 : ℝ), t * x.1 w; 0, 1], fun w => toGL !![(1 : ℂ), (t : ℂ) * x.2 w; 0, 1]), 1)
def lam (x : (RP k → ℝ) × (CP k → ℂ)) (a : k) : ℝ :=
  (∑ w, dk ℝ * RCLike.re (reE w a * x.1 w)) + ∑ w, dk ℂ * RCLike.re (coE w a * x.2 w)
theorem globalWhittakerFunction_diagOne_mul_oneParam (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (x : (RP k → ℝ) × (CP k → ℂ)) {a : k} (ha : a ≠ 0) (t : ℝ) :
    GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t) = GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a)) * eR (lam x a) t := by
  have hR : ∀ w, D.WR w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).1.1 w) =
      cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w a * (t * x.1 w)) : ℝ)) * D.WR w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a)).1.1 w) :=
    fun w => by
      show D.WR w (Matrix.GeneralLinearGroup.map (reE w) (dk1 a) * toGL !![(1 : ℝ), t * x.1 w; 0, 1]) =
        _ * D.WR w (Matrix.GeneralLinearGroup.map (reE w) (dk1 a))
      rw [map_diagOne _ ha, d_n ((reE w).injective.ne ha |>.trans_eq (map_zero _)) _]
      exact (D.re w).1.wh _ (D.hWR w).1 _ _
  have hC : ∀ w, D.WC w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).1.2 w) =
      cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w a * ((t : ℂ) * x.2 w)) : ℝ)) *
        D.WC w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a)).1.2 w) := fun w => by
      show D.WC w (Matrix.GeneralLinearGroup.map (coE w) (dk1 a) * toGL !![(1 : ℂ), (t : ℂ) * x.2 w; 0, 1]) =
        _ * D.WC w (Matrix.GeneralLinearGroup.map (coE w) (dk1 a))
      rw [map_diagOne _ ha, d_n ((coE w).injective.ne ha |>.trans_eq (map_zero _)) _]
      exact (D.co w).1.wh _ (D.hWC w).1 _ _
  have hf : (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).2 = (rationalToAdelicGL₄ k (Fin 2) (dk1 a)).2 := by
    simp [gt]
  rw [GlobalWhittakerFunction, GlobalWhittakerFunction, Finset.prod_congr rfl fun w _ => hR w, Finset.prod_congr rfl fun w _ => hC w, hf,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  have e : (∑ w : RP k, 2 * Real.pi * I * ((dk ℝ * RCLike.re (reE w a * (t * x.1 w)) : ℝ) : ℂ)) +
      ∑ w : CP k, 2 * Real.pi * I * ((dk ℂ * RCLike.re (coE w a * ((t : ℂ) * x.2 w)) : ℝ) : ℂ) =
      2 * Real.pi * I * ((lam x a * t : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    rw [lam, add_mul, Finset.sum_mul, Finset.sum_mul]
    push_cast
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · simp only [RCLike.re_to_real]; push_cast; ring
    · rw [show coE w a * ((t : ℂ) * x.2 w) = (t : ℂ) * (coE w a * x.2 w) by ring, RCLike.re_to_complex,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      push_cast; ring
  rw [eR, ← e, Complex.exp_add]
  ring
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem lam_sub (x : (RP k → ℝ) × (CP k → ℂ)) (a b : k) : lam x (a - b) = lam x a - lam x b := by
  simp only [lam, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
theorem countable_k : Countable k :=
  Function.Injective.countable (Module.finBasis ℚ k).equivFun.injective
theorem exists_x : ∃ x : (RP k → ℝ) × (CP k → ℂ), ∀ β : k, β ≠ 0 → lam x β ≠ 0 := by
  haveI := countable_k (k := k)
  by_cases hR : Nonempty (RP k)
  · obtain ⟨w0⟩ := hR
    refine ⟨(Pi.single w0 1, 0), fun β hβ => ?_⟩
    have : lam (Pi.single w0 1, 0) β = reE w0 β := by
      rw [lam, Finset.sum_eq_single w0 (fun w _ hw => by simp [Pi.single_eq_of_ne hw]) (by simp)]
      simp [dk]
    rw [this]
    exact (reE w0).injective.ne hβ |>.trans_eq (map_zero _)
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace k))
    have hw : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun h => hR ⟨⟨w, h⟩⟩
    set w0 : CP k := ⟨w, hw⟩
    set f : k → ℝ := fun β => (coE w0 β).re / (coE w0 β).im
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s ∉ Set.range f := by
      by_contra h
      push_neg at h
      exact Cardinal.not_countable_real ((Set.countable_range f).mono fun s _ => h s)
    refine ⟨(0, Pi.single w0 (1 + s * I)), fun β hβ h0 => ?_⟩
    have e : lam (0, Pi.single w0 (1 + s * I)) β = 2 * ((coE w0 β).re - s * (coE w0 β).im) := by
      rw [lam, Finset.sum_eq_single w0 (fun w _ hw => by simp [Pi.single_eq_of_ne hw]) (by simp)]
      simp [dk, Complex.finrank_real_complex, Complex.mul_re]
      ring
    rw [e] at h0
    have him : (coE w0 β).im ≠ 0 := by
      intro him
      have hre : (coE w0 β).re = 0 := by rw [him] at h0; linarith
      exact ((coE w0).injective.ne hβ |>.trans_eq (map_zero _)) (Complex.ext hre him)
    exact hs ⟨β, by simp only [f]; rw [div_eq_iff him]; linarith [mul_comm s (coE w0 β).im]⟩
theorem nzD (hA : WhittakerSeriesConverges) (hF : WhittakerSpanIsLocalFamily) : NzD := by
  intro k _ D
  obtain ⟨ξ, hξ, h1⟩ := UnitaryConverseTheorem.exists_one (hF k D)
  refine ⟨ξ, hξ, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx⟩ := exists_x (k := k)
  haveI := countable_k (k := k)
  haveI : Countable kˣ := Function.Injective.countable Units.val_injective
  have hinj : Function.Injective fun a : SU D.S => lam x ((a : kˣ) : k) := fun a b e => by
    by_contra hab
    have : ((a : kˣ) : k) - ((b : kˣ) : k) ≠ 0 := sub_ne_zero.2 fun e' => hab (Subtype.ext (Units.ext e'))
    exact hx _ this (by rw [lam_sub]; exact sub_eq_zero.2 e)
  have hsum : Summable fun a : SU D.S => ‖GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)))‖ := by
    simpa using (hA k D ξ hξ).1 1
  have h0 : ∀ t : ℝ, ∑' a : SU D.S, GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k))) * eR (lam x ((a : kˣ) : k)) t = 0 :=
    fun t => by
      have := hcon (gt x t) rfl
      unfold U at this
      rw [← this]
      exact tsum_congr fun a => (globalWhittakerFunction_diagOne_mul_oneParam D ξ x (a : kˣ).ne_zero t).symm
  have h1S : (1 : kˣ) ∈ SU D.S := fun u _ => by simp
  have := bohr _ _ hinj hsum h0 ⟨1, h1S⟩
  have hd : dk1 (1 : k) = 1 := Units.ext (by
    rw [diagOne_val (one_ne_zero : (1 : k) ≠ 0)]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp only [Units.val_one, hd, map_one, GlobalWhittakerFunction] at this
  refine (mul_ne_zero (mul_ne_zero ?_ ?_) h1) this
  · exact Finset.prod_ne_zero_iff.2 fun w _ => (D.hWR w).2
  · exact Finset.prod_ne_zero_iff.2 fun w _ => (D.hWC w).2
end BaseChangeAndInduction.Cp
end
end
