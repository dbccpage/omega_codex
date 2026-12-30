import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UniformiserEigenvalue
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.Arcs (Mv ft zl yl ordAt muAt intAt)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsUniformiserRootMatrix)
open RamanujanBound.Change (localAdditiveCharacter₂)
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k} {δ ϖ : (v.adicCompletion k)ˣ}

variable (δ) in
def PP (x : Matrix (Fin m) (Fin m) (v.adicCompletion k)) : Prop := ∀ a b : Fin m,
  if a < b then ‖x a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val) else ‖x a b‖ < ‖δ.val‖ ^ ((b.val : ℤ) - a.val)
variable (δ ϖ) in
def ell (x : Matrix (Fin m) (Fin m) (v.adicCompletion k)) : v.adicCompletion k := (∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = b.val then x a b else 0) +
  ∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then x a b * δ ^ m / ϖ else 0
variable (δ ϖ) in
def Phi (x : Mv m v) : ℂ := if PP δ (of x - 1) then localAdditiveCharacter₂ 1 v (-ell δ ϖ (of x)) else 0

theorem additiveCharacter_local_eq (x : v.adicCompletion k) : psi (ev v x) = localAdditiveCharacter₂ 1 v x := (Arcs.LocalZetaIntegralTheory.psi_eq v x).trans (Arcs.FinitePlaceFourierBounds.psi_eq x)
theorem d0 (n : ℤ) : 0 < ‖δ.val‖ ^ n := zpow_pos (norm_pos_iff.2 δ.ne_zero) n

theorem inJ {u} (hu : ‖u‖ = 1) (x : AdicGeneralLinear v m) : InJ v δ u x ↔ PP δ (x.val - u • 1) := (and_iff_right hu).trans <| forall₂_congr fun a b => by
  by_cases e : a = b
  · subst e; simp
  · simp [e]

theorem chi_one (x : AdicGeneralLinear v m) : chi v δ ϖ 1 x = localAdditiveCharacter₂ 1 v (ell δ ϖ x.val) := by simp [chi, additiveCharacter_local_eq, ell, sup]

theorem PP.add {x y : Matrix (Fin m) (Fin m) (v.adicCompletion k)} (hx : PP δ x) (hy : PP δ y) : PP δ (x + y) := fun a b => by
  have h1 := hx a b
  have h2 := hy a b
  have := IsUltrametricDist.norm_add_le_max (x a b) (y a b)
  split_ifs at h1 h2 ⊢
  exacts [this.trans (max_le h1 h2), this.trans_lt (max_lt h1 h2)]

theorem PP.neg {x : Matrix (Fin m) (Fin m) (v.adicCompletion k)} (hx : PP δ x) : PP δ (-x) := fun a b => by simpa using hx a b
theorem PP.zero : PP (m := m) δ 0 := fun a b => by simp [d0, (d0 _).le]

theorem PP.isOpen : IsOpen {x : Matrix (Fin m) (Fin m) (v.adicCompletion k) | PP δ x} := by
  simp only [PP, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  have c : Continuous fun x : Matrix (Fin m) (Fin m) (v.adicCompletion k) => x a b := by fun_prop
  split_ifs
  · simpa [Set.preimage] using (IsUltrametricDist.isOpen_closedBall 0 (d0 (δ := δ) _).ne').preimage c
  · exact isOpen_lt c.norm continuous_const

theorem ell_add (x y : Matrix (Fin m) (Fin m) (v.adicCompletion k)) : ell δ ϖ (x + y) = ell δ ϖ x + ell δ ϖ y := by
  simp only [ell, Matrix.add_apply, add_mul, add_div, ite_add_zero, Finset.sum_add_distrib]; ring

theorem Phi_add (x p : Mv m v) (hp : PP δ (of p)) : Phi δ ϖ (x + p) = Phi δ ϖ x * localAdditiveCharacter₂ 1 v (-ell δ ϖ (of p)) := by
  have : PP δ (of x + of p - 1) ↔ PP δ (of x - 1) := ⟨fun h => by convert h.add hp.neg using 1; abel, fun h => by convert h.add hp using 1; abel⟩
  simp only [Phi, ← of_add_of, this, ell_add, neg_add, AddChar.map_add_eq_mul, ite_mul, zero_mul]

theorem step (hδ : HasAddCharConductorMaximalIdeal v δ) : RamanujanBound.Change.IsStep (Phi (m := m) δ ϖ) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro
    (isCompact_univ_pi fun a : Fin m => isCompact_univ_pi fun b : Fin m => isCompact_closedBall ((1 : Matrix _ _ _) a b) (‖δ.val‖ ^ ((b.val : ℤ) - a.val)))
      fun x hx => ite_eq_right fun h => hx fun a _ b _ => ?_⟩
  · have c : Continuous fun y : Mv m v => of (y - x) := continuous_id.sub continuous_const
    have ce : Continuous (ell (m := m) δ ϖ) := by
      refine .add ?_ ?_ <;> refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_ <;> split_ifs <;> fun_prop
    have c2 : Continuous fun y : Mv m v => ‖-ell δ ϖ (of (y - x)) / δ‖ := ((ce.comp c).neg.div_const _).norm
    filter_upwards [c.continuousAt.eventually_mem (PP.isOpen.mem_nhds (show PP δ (of (x - x)) by simpa using PP.zero)),
      c2.continuousAt.eventually_lt (continuousAt_const (x := x) (y := 1)) (by simp [ell])] with y h1 h2
    have := hδ.1 _ h2
    rw [mul_div_cancel₀ _ δ.ne_zero, additiveCharacter_local_eq] at this
    rw [← add_sub_cancel x y, Phi_add _ _ h1, this, mul_one]
  · have := h a b
    rw [mem_closedBall_iff_norm]
    split_ifs at this
    exacts [this, this.le]

theorem char_eq_one_of_fourier_ne_zero {y : Mv m v} (h : ft (Phi δ ϖ) y ≠ 0) (p : Matrix (Fin m) (Fin m) (v.adicCompletion k)) (hp : PP δ p) : localAdditiveCharacter₂ 1 v (-(ell δ ϖ p + (p * of y).trace)) = 1 := by
  refine (mul_eq_right₀ h).1 (Eq.symm ?_)
  rw [ft, ← integral_const_mul, ← integral_add_right_eq_self _ (of.symm p)]
  congr 1; funext x
  rw [Phi_add _ (of.symm p) hp]
  simp only [Arcs.FinitePlaceFourierBounds.psi_eq, ← of_add_of, add_mul, trace_add, neg_add, AddChar.map_add_eq_mul, Equiv.apply_symm_apply]
  ring

theorem col (hm : 2 ≤ m) (hϖ : ‖ϖ.val‖ < 1) {g : AdicGeneralLinear v m} (hg : IsUniformiserRootMatrix v δ ϖ g) (i j : Fin m) (t : v.adicCompletion k)
    (ht : if j < i then ‖t‖ < ‖δ.val‖ ^ ((j.val : ℤ) - i.val) else ‖t‖ ≤ ‖δ.val‖ ^ ((j.val : ℤ) - i.val)) :
    PP δ (g.val * single i j t) ∧ ell δ ϖ (g.val * single i j t) = if j = i then δ * t else 0 := by
  have e : ∀ a b, (g.val * single i j t) a b = if b = j then g.val a i * t else 0 := fun a b => by
    split_ifs with h
    · rw [h, mul_single_apply_same]
    · rw [mul_single_apply_of_ne _ _ _ _ _ h]
  have D0 : ‖δ.val‖ ≠ 0 := norm_ne_zero_iff.2 δ.ne_zero
  have D1 : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  constructor
  · intro a b
    rw [e, hg]
    by_cases hb : b = j
    swap
    · simp [hb, d0, (d0 _).le]
    subst hb
    by_cases h1 : a.val + 1 = i.val
    · rw [ite_eq_left rfl, ite_eq_left h1, norm_mul, show (b.val : ℤ) - a.val = 1 + (b.val - i.val) by omega, zpow_one_add₀ D0]
      split_ifs at ht ⊢ with h2 h3 h3
      · omega
      · gcongr
      · gcongr
      · omega
    by_cases h2 : a.val + 1 = m ∧ i.val = 0
    · rw [ite_eq_right (by omega)] at ht
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2, norm_mul, norm_div, norm_mul, norm_pow, show (b.val : ℤ) - a.val = 1 - (m : ℕ) + (b.val - i.val) by omega,
        zpow_add₀ D0, zpow_sub₀ D0 1, zpow_one, zpow_natCast]
      refine mul_lt_mul' ?_ ?_ ?_ ?_ |>.trans_le' (le_of_eq (mul_comm _ _)) |>.trans_le (le_of_eq (mul_comm _ _))
      exacts [ht, div_lt_div_of_pos_right (mul_lt_of_lt_one_left D1 hϖ) (by positivity), by positivity, d0 _]
    · simp [h1, h2, d0, (d0 _).le]
  · have s : ∀ (P : Fin m → Prop) [DecidablePred P] (c : v.adicCompletion k), ∑ b, (if P b then (if b = j then c else 0) else 0) = if P j then c else 0 := fun P _ c => by
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp
    simp only [ell, e, ite_mul, ite_div, zero_mul, zero_div, s, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (⟨if j.val = 0 then m - 1 else j.val - 1, by split_ifs <;> omega⟩ : Fin m) (fun a _ ha => ?_) (by simp), hg]
    · have := δ.ne_zero
      have := ϖ.ne_zero
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | (simp; done) | (simp; field_simp)
    · rw [Ne, Fin.ext_iff] at ha
      simp only at ha
      rw [ite_eq_right (by split_ifs at ha <;> omega), ite_eq_right (by split_ifs at ha <;> omega), add_zero]

theorem supp (hm : 2 ≤ m) (hδ : HasAddCharConductorMaximalIdeal v δ) (hϖ : ‖ϖ.val‖ < 1) {g : AdicGeneralLinear v m} (hg : IsUniformiserRootMatrix v δ ϖ g) {y : AdicGeneralLinear v m} (h : ft (Phi δ ϖ) (of.symm y.val) ≠ 0) :
    InJ v δ (-1) (blockScalarDiagonal m δ⁻¹ * y * g) := by
  obtain ⟨x₀, h1, h2⟩ := hδ.2
  refine (inJ (by simp) _).2 fun j i => by_contra fun hn => h2 ?_
  set z := ((blockScalarDiagonal m δ⁻¹ * y * g : AdicGeneralLinear v m).val - (-1 : v.adicCompletion k) • 1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) j i with hz
  have e : ‖δ.val‖ ^ ((j.val : ℤ) - i.val) = (‖δ.val‖ ^ ((i.val : ℤ) - j.val))⁻¹ := by rw [← _root_.zpow_neg, neg_sub]
  have z0 : 0 < ‖z‖ := by
    split_ifs at hn
    exacts [(d0 _).trans (not_le.1 hn), (d0 _).trans_le (not_lt.1 hn)]
  have l : ‖-x₀ / z‖ ≤ ‖z‖⁻¹ := by rw [norm_div, norm_neg, ← one_div]; gcongr
  obtain ⟨c1, c2⟩ := col hm hϖ hg i j (-x₀ / z) (by
    rw [e]
    split_ifs at hn ⊢
    exacts [l.trans_lt (inv_strictAnti₀ (d0 _) (not_le.1 hn)), l.trans (inv_anti₀ (d0 _) (not_lt.1 hn))])
  rw [additiveCharacter_local_eq, ← char_eq_one_of_fourier_ne_zero h _ c1, c2, Equiv.apply_symm_apply, trace_mul_cycle, trace_mul_single]
  have : δ * z = (if j = i then δ.val else 0) + (y.val * g.val) j i := by
    simp [hz, scalarUnit_val_eq_smul_one, one_apply, mul_add, add_comm]
  congr 1
  have z1 := norm_pos_iff.1 z0
  calc _ = -(δ * z * (-x₀ / z)) := by field_simp
    _ = _ := by rw [this]; simp [add_mul]; ring

end GeneralLinearForms.TwistedTrace.SignLemmas
