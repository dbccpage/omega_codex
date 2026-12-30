import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Kernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ChainBaseCase
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.DeepPlace

noncomputable section
namespace GeneralLinearForms.Steinberg.Kern
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (power)
open Grand.Jacquet (RealMat realMat)
open scoped Classical ComplexConjugate Pointwise ComplexOrder
open Arcs Arcs.KernelSupportBounds Arcs.RecursiveChain Arcs.ActionOperators
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

lemma pow_nhds {M : Type} [TopologicalSpace M] [Monoid M] [ContinuousMul M] (n : ℕ) : ∀ W ∈ 𝓝 (1 : M), ∃ V ∈ 𝓝 (1 : M), V ^ n ⊆ W := by
  induction n with
  | zero => exact fun W h => ⟨W, h, by simpa using mem_of_mem_nhds h⟩
  | succ n ih =>
    intro W h
    obtain ⟨U, hU, e⟩ := exists_nhds_one_split h
    obtain ⟨V, hV, e'⟩ := ih U hU
    refine ⟨V ∩ U, inter_mem hV hU, pow_succ (V ∩ U) n ▸ Set.mul_subset_iff.2 fun x hx y hy => e x (e' ?_) y hy.2⟩
    exact Set.pow_subset_pow_left Set.inter_subset_left hx

lemma unit_of {x z : GA r E} (hx : Int' x.1) (hz : Int' z.1) (h : x * z ∈ unitsOff r ∅) : x ∈ unitsOff r ∅ :=
  mem_unitsOff_empty.2 fun i j => ⟨hx i j, by
    have := hz.mul (unit_int (inv_mem h)) i j
    rwa [← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left] at this⟩

structure Nice (S : Finset (Place E)) (V : Set (GL (Fin r) (mixedEmbedding.mixedSpace E))) (κ : GA r E → ℂ) : Prop where
  good : ∃ C ≥ 0, Good C κ
  bi : ∀ x ∈ unitsOff r ∅, compArch x = 1 → ∀ y, κ (x * y) = κ y ∧ κ (y * x) = κ y
  supp : ∀ y, κ y ≠ 0 → Int' y.1 ∧ compArch y ∈ V ∧ ∀ v ∈ S, comp v y ∈ maximalCompact r v
  pos : (∀ y ∈ unitsOff r ∅, 0 ≤ κ y) ∧ 0 < (κ 1).re

variable {S : Finset (Place E)} {V V' : Set (GL (Fin r) (mixedEmbedding.mixedSpace E))} {κ κ' f : GA r E → ℂ}

lemma Nice.int (h : Nice S V κ) : Integrable κ .haar := by
  obtain ⟨C, -, h⟩ := h.good
  exact good_int h

lemma Nice.cv (h : Nice S V κ) (h' : Nice S V' κ') : Nice S (V * V') (cv κ κ') := by
  obtain ⟨C, c, g⟩ := h.good
  obtain ⟨C', c', g'⟩ := h'.good
  have p : ∀ y ∈ unitsOff r ∅, ∀ x, 0 ≤ κ x * κ' (x⁻¹ * y) := fun y m x => by
    by_cases z : κ x * κ' (x⁻¹ * y) = 0
    · exact z.ge
    have u := unit_of (h.supp _ (left_ne_zero_of_mul z)).1 (h'.supp _ (right_ne_zero_of_mul z)).1 (by rwa [mul_inv_cancel_left])
    exact mul_nonneg (h.pos.1 _ u) (h'.pos.1 _ (mul_mem (inv_mem u) m))
  refine ⟨⟨_, by positivity, good_kernelConvolution c c' g g'⟩, fun x m a y => ⟨?_, ?_⟩, fun y hy => ?_, fun y m => integral_nonneg (p y m), ?_⟩
  · unfold KernelSupportBounds.cv
    rw [← integral_mul_left_eq_self _ x]
    congr 1; ext z
    rw [(h.bi x m a z).1, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · unfold KernelSupportBounds.cv
    congr 1; ext z
    rw [← mul_assoc, (h'.bi x m a _).2]
  · obtain ⟨x, z, hx, hz, rfl⟩ := exists_mul_of_kernelConvolution_ne_zero hy
    obtain ⟨a, b, d⟩ := h.supp x hx
    obtain ⟨a', b', d'⟩ := h'.supp z hz
    simp only [map_mul]
    exact ⟨a.mul a', Set.mul_mem_mul b b', fun v m => mul_mem (d v m) (d' v m)⟩
  · obtain ⟨Ω, o, s⟩ := g.compact C'
    refine (ChainBaseCase.re_int (g.continuous.mul (g'.continuous.comp (continuous_inv.mul continuous_const))) (.intro o fun x n => ?_)
      fun x => (p 1 (one_mem _) x).1).2 1 ?_
    · by_contra z
      have := g'.low _ (right_ne_zero_of_mul z)
      simp only [Pi.mul_apply, mul_one, detPos_inv] at this
      exact n (s x (left_ne_zero_of_mul z) (by linarith))
    · have := (h.pos.1 1 (one_mem _)).2
      simp only [Pi.mul_apply, Function.comp, inv_one, mul_one, Complex.mul_re, ← this]
      simpa using mul_pos h.pos.2 h'.pos.2

lemma detPos_unit {x : GA r E} (h : x ∈ unitsOff r ∅) (a : compArch x = 1) : detPos x = 0 := by
  have h1 : detNorm x = 1 := by
    rw [detNorm_apply, inorm_eq, Matrix.GeneralLinearGroup.val_det_apply, arch_det, a]
    have (v : Place E) : ‖ev v x.1.det‖ = 1 := by
      rw [norm_eq_zpow (n := 0) (by rw [val_det h, WithZero.exp_zero]), zpow_zero]
    simp [this]
  have := log_detNorm x
  rw [h1, Real.log_one] at this
  linarith

lemma chi_fin (c : Place E → ℂ) (x : GA r E) : (fun w => c w ^ (ordAt (ev w x.1.det)).toNat).HasFiniteMulSupport := by
  obtain ⟨S, hS⟩ := (eventually_unitsOff x).exists
  refine S.finite_toSet.subset fun w e => ?_
  by_contra n
  exact e (by simp [ord_unit (Grand.Jacquet.mem_compact_iff.1 (mem_unitsOff.1 hS w n)).2])

lemma power_real (R : ℝ) (x : GA r E) : power R x = Real.exp (-R * detPos x) := by rw [power]; push_cast; rfl

variable {φ : RealMat r r E → ℂ} {R : ℝ}

lemma ker_conj (c : Place E → ℂ) (h : ∀ u, (‖φ u‖ : ℂ) = φ u) : ker (fun v => conj (c v)) φ R 0 = fun x => conj (ker c φ R 0 x) := by
  ext x
  simp only [ker_zero]
  split_ifs
  · rw [map_mul, map_mul, ← h, power_real, Complex.conj_ofReal, Complex.conj_ofReal, chi, chi, map_finprod _ (chi_fin c x)]
    simp only [map_pow]
  · simp

lemma nice_ker (hr : 1 ≤ r) (hφ : Bump φ) (hR : r < R) (h1 : ∀ u, (‖φ u‖ : ℂ) = φ u) (h2 : φ (realMat (1 : GA r E).1) = 1)
    (h3 : ∀ x ∈ unitsOff r ∅, φ (realMat (x : GA r E).1) ≠ 0 → compArch x ∈ V) {c : Place E → ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (hS : ∀ v ∈ S, c v = 0) :
    Nice S V (ker c φ R 0) := by
  obtain ⟨C, a, b⟩ := good_ker hr hφ hR
  refine ⟨⟨C, a, b c 0 hc⟩, fun x m a y => ?_, fun y hy => ?_, fun y m => ?_, ?_⟩
  · have r1 : realMat (x * y).1 = realMat y.1 := real_congr (by rw [map_mul, a, one_mul])
    have r2 : realMat (y * x).1 = realMat y.1 := real_congr (by rw [map_mul, a, mul_one])
    have i := int_iff m y
    unfold Int' at i
    simp only [ker_zero, r1, r2, chi_mul c m y, i, power_real, detPos_mul, detPos_unit m a, zero_add, add_zero, and_self]
  · rw [ker_zero] at hy
    obtain ⟨i, e⟩ := ite_ne_right_iff.1 hy
    have e := left_ne_zero_of_mul e
    refine ⟨i, ?_, fun v m => ?_⟩
    · have := h3 (Spectrum.archGL (compArch y)) (mem_unitsOff.2 fun v _ => by rw [Spectrum.comp_archGL]; exact one_mem _)
        (by rw [real_congr (y := y) (Spectrum.compArch_archGL _)]; exact left_ne_zero_of_mul e)
      rwa [Spectrum.compArch_archGL] at this
    · have b : ∀ j l, ‖(comp v y).1 j l‖ ≤ 1 := fun j l => mem_integral.1 (i j l) v
      have d : (comp v y).1.det ≠ 0 := (comp v y).det_ne_zero
      have o := ord_nonneg d (int_det b)
      refine mem_max.2 ⟨b, ?_⟩
      by_contra n
      refine right_ne_zero_of_mul e (finprod_eq_zero _ v ?_ (chi_fin c y))
      rw [hS v m, ev_det]
      refine zero_pow fun z => n ?_
      rw [norm_ord d, show ordAt (comp v y).1.det = 0 by omega, neg_zero, zpow_zero]
  · rw [ker_unit _ _ _ m, ← h1, power_real, ← Complex.ofReal_mul]
    exact Complex.zero_le_real.2 (by positivity)
  · rw [ker_unit _ _ _ (one_mem _), h2, Grand.Jacquet.power_one]; simp

lemma unit_of_deg {y : GA r E} (i : Int' y.1) (a : ‖(compArch y).1.det‖ ^ Module.finrank ℚ E < 2 * Real.exp (-(1 / 2))) (d : detPos y ≤ 1 / 2) :
    y ∈ unitsOff r ∅ := mem_unitsOff.2 fun v _ => by
  refine Grand.Jacquet.mem_compact_iff.2 ⟨fun j l => mem_integral.1 (i j l) v, le_antisymm (mem_integral.1 i.det v) (not_lt.1 fun n => ?_)⟩
  have h1 := inorm_le (x := Matrix.GeneralLinearGroup.det y) (r := ‖(compArch y).1.det‖) ⟨(congrArg _ (arch_det y)).le, i.det⟩ {v}
  rw [← detNorm_apply, detNorm_eq_exp, Finset.prod_singleton, Matrix.GeneralLinearGroup.val_det_apply] at h1
  have q : (2 : ℝ) ≤ pnorm v := by
    have : 1 < pnorm v := by exact_mod_cast one_lt_pnorm' v
    exact_mod_cast this
  have h2 := (norm_lt_one_iff.1 n).trans (inv_anti₀ two_pos q)
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg (compArch y).1.det) (Module.finrank ℚ E))
  linarith [Real.exp_le_exp.2 (neg_le_neg d)]

lemma int_conj (h : Integrable κ .haar) : Integrable (fun x => conj (κ x)) .haar :=
  (Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.integrable_comp h :)

lemma convolution_conj : cv (fun x => conj (κ x)) (fun x => conj (κ' x)) = fun x => conj (cv κ κ' x) := by
  ext y
  simp only [KernelSupportBounds.cv, ← integral_conj, map_mul]

variable (o : GA r E →* GA r E)
def op (κ f : GA r E → ℂ) (g : GA r E) : ℂ := ∫ x, κ x * f (g * (o x)⁻¹) ∂.haar
variable {o} (ho : Continuous o)
include ho

lemma boundedContinuous_kernelOperator (hk : Integrable κ .haar) (hf : Bc f) : Bc (op o κ f) := by
  obtain ⟨hc, C, hC⟩ := hf
  have b g : ∀ᵐ x ∂Measure.haar, ‖κ x * f (g * (o x)⁻¹)‖ ≤ ‖κ x‖ * C := .of_forall fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  exact ⟨continuous_of_dominated (fun g => hk.1.mul (hc.comp (continuous_const.mul ho.inv)).aestronglyMeasurable) b (hk.norm.mul_const C)
    (.of_forall fun x => continuous_const.mul (hc.comp (continuous_id.mul continuous_const))), _,
    fun g => norm_integral_le_of_norm_le (hk.norm.mul_const C) (b g)⟩

lemma operator_convolution (hk : Integrable κ .haar) (hk' : Integrable κ' .haar) (hf : Bc f) : op o (cv κ κ') f = op o κ' (op o κ f) := by
  ext g
  have F : Bc fun y => f (g * (o y)⁻¹) := ⟨hf.1.comp (continuous_const.mul ho.inv), hf.2.imp fun C h _ => h _⟩
  have key : ∀ F : GA r E → ℂ, Bc F → ∫ y, cv κ κ' y * F y ∂.haar = ∫ z, κ' z * ∫ x, κ x * F (x * z) ∂.haar ∂.haar := fun F hF => by
    have e := congrFun (act_act hk hk' hF) 1
    have s := integral_integral_swap (f := fun x y => κ x * κ' y * F (x * y)) (int_prod hk hk' hF)
    simp only [Arcs.act, one_mul] at e
    rw [← e]
    simp only [← integral_const_mul, ← mul_assoc (κ _), s]
    simp only [mul_left_comm (κ' _), mul_assoc (κ _)]
  have := key _ F
  simp only [map_mul, _root_.mul_inv_rev, ← mul_assoc g] at this
  exact this

open DeepLevelComparison PieriHermiteIntegrals in
lemma factor (hh : St_haar E) {v : Place E} (o1 : ∀ x, comp v (o x) = comp v x) (o2 : ∀ m, o (matrixAt v m) = matrixAt v m)
    {p : GL (Fin r) (Loc v) → ℂ} (w : ∀ x ∈ maximalCompact r v, ∀ g, p (g * x) = p g) {c : ℂ} (hκ : Continuous κ) (hf : Continuous f)
    (hV : ∀ g h, comp v g = 1 → f (g * matrixAt v h) = p h * f g)
    (hk : ∀ x, comp v x = 1 → ∀ m, κ (x * matrixAt v m) = (if ∀ j l, ‖m j l‖ ≤ 1 then c ^ (ordAt m.1.det).toNat else 0) * κ x)
    (h1 : step c p 1 = 1) (g h) (hg : comp v g = 1) : op o κ f (g * matrixAt v h) = step c p h * op o κ f g := by
  obtain ⟨-, -, -, h4⟩ := hh.haar r v
  have key h : op o κ f (g * matrixAt v h) = step c p h * ∫ x in comp v ⁻¹' maximalCompact r v, κ (off v x) * f (g * (o (off v x))⁻¹) ∂.haar := by
    have sp := hh.split r v
    have m : Continuous fun x => κ x * f (g * matrixAt v h * (o x)⁻¹) := hκ.mul (hf.comp (continuous_const.mul ho.inv))
    have := integral_map sp.measurable.aemeasurable (μ := (Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v)) m.aestronglyMeasurable
    rw [sp.map_eq] at this
    rw [op, this, PieriHermiteIntegrals.step, hh.int, mul_comm, ← integral_prod_mul]
    refine integral_congr_ae ?_
    have ae : ∀ᵐ z ∂((Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v)), comp v (z.1 : GA r E) ∈ maximalCompact r v :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Bounded.isOpen_maximalCompact.preimage continuous_comp).measurableSet)
    filter_upwards [ae] with ⟨x, y⟩ hx
    dsimp only at hx ⊢
    have c0 := (o1 _).trans (comp_off (v := v) x)
    have c1 : comp v (g * (o (off v x))⁻¹) = 1 := by rw [map_mul, map_inv, hg, c0, inv_one, mul_one]
    have e1 : x * matrixAt v y = off v x * matrixAt v (comp v x * y) := by rw [map_mul, ← mul_assoc, off_mul]
    have e2 : g * matrixAt v h * (o (off v x * matrixAt v (comp v x * y)))⁻¹ = g * (o (off v x))⁻¹ * matrixAt v (h * y⁻¹ * (comp v x)⁻¹) := by
      rw [mul_assoc g (o (off v x))⁻¹, (commute_matrixAt c0 _).inv_left.eq, map_mul o, o2]; simp only [map_mul, map_inv]; group
    rw [e1, e2, hV _ _ c1, hk _ (comp_off x), w _ (inv_mem hx), pieriIntegrand, ord_congr (y := y.1.det)]
    · simp only [int_left hx]
      split_ifs <;> ring
    · rw [Units.val_mul, det_mul, norm_mul, (mem_max.1 hx).2, one_mul]
  have k1 := key 1
  rw [map_one, mul_one, h1, one_mul] at k1
  rw [key, k1]

end GeneralLinearForms.Steinberg.Kern
