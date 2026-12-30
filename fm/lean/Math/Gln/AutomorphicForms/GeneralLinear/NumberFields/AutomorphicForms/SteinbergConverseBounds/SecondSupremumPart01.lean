import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Kernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.EulerProduct

noncomputable section
namespace GeneralLinearForms.Steinberg.SecondSupremumBound
open GeneralLinearForms.Arcs NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Topology Grand.Cusp
open MeasureTheory hiding integral
open RamanujanBound.Change hiding act
open Filter hiding ker
open Grand.Edge (Mat power)
open Grand.Jacquet (RealMat realMat cellTest)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
open ActionOperators KernelSupportBounds
variable {E : Type} [Field E] [NumberField E] {r n : ℕ} {S : Finset (Place E)}

structure IsOff (S : Finset (Place E)) (o : GA r E →* GA r E) : Prop where
  cont : Continuous o
  arch (y) : compArch (o y) = compArch y
  fin (v y) : comp v (o y) = if v ∈ S then 1 else comp v y

variable {a : ℕ → Place E → ℂ} {φ : RealMat r r E → ℂ} {w : ℂ} {ξ : ℕ → Mat r r E} {c : Place E → ℂ} {o : GA r E →* GA r E}

theorem ops_left (g : GA r E) : ∀ n F h, ops a φ w ξ n (fun y => F (g * y)) h = ops a φ w ξ n F (g * h)
  | 0, _, _ => rfl
  | n + 1, F, h => by
    rw [ops, ops, ← ops_left g n]
    congr 1; funext y; simp only [act, mul_assoc]

theorem ops_congr {ξ' : ℕ → Mat r r E} : ∀ n F, (∀ i < n, ξ i = ξ' i) → ops a φ w ξ n F = ops a φ w ξ' n F
  | 0, _, _ => rfl
  | n + 1, F, h => by rw [ops, ops, h n n.lt_succ_self, ops_congr n _ fun i hi => h i (hi.trans n.lt_succ_self)]

theorem int_ker (hr : 1 ≤ r) (hφ : Bump φ) (hw : r < w.re) (hc : ∀ v, ‖c v‖ ≤ 1) (ξ : Mat r r E) : Integrable (ker c φ w ξ) .haar := by
  obtain ⟨C, -, h⟩ := good_ker (E := E) hr hφ hw
  have := good_power (h c ξ hc) (w := w - w.re) (by simp)
  rwa [← ker_add, add_sub_cancel] at this

theorem ops_ker (hi : ∀ i, Integrable (ker (a i) φ w (ξ i)) .haar) : ∀ n, ∃ κ, Integrable κ .haar ∧ ∀ F, Bc F → ops a φ w ξ (n + 1) F = act κ F
  | 0 => ⟨_, hi 0, fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨κ, h, e⟩ := ops_ker hi n
    exact ⟨_, integrable_kernelConvolution h (hi (n + 1)), fun F hF => by rw [ops, e _ (isBoundedContinuous_act (hi _) hF), act_act h (hi _) hF]⟩

theorem boundedContinuous_integral_mul_kernel {k : GA r E → ℂ} (hk : Integrable k .haar) {Γ : GA r E → GA r E → ℂ} (hc : Continuous Γ.uncurry) {C : ℝ} (hb : ∀ y h, ‖Γ y h‖ ≤ C) :
    Bc fun h => ∫ y, k y * Γ y h ∂.haar := by
  have b (h y) : ‖k y * Γ y h‖ ≤ ‖k y‖ * C := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  exact ⟨continuous_of_dominated (bound := fun x => ‖k x‖ * C) (fun g => hk.1.mul (hc.uncurry_right g).aestronglyMeasurable)
    (fun g => .of_forall (b g)) (hk.norm.mul_const C) (.of_forall fun x => continuous_const.mul (hc.uncurry_left x)), _,
    fun h => norm_integral_le_of_norm_le (hk.norm.mul_const C) (.of_forall (b h))⟩

theorem ops_swap (hi : ∀ i, Integrable (ker (a i) φ w (ξ i)) .haar) {Γ : GA r E → GA r E → ℂ} (hc : Continuous Γ.uncurry) {C : ℝ}
    (hb : ∀ y h, ‖Γ y h‖ ≤ C) (n : ℕ) : (Bc fun y => ops a φ w ξ n (Γ y) 1) ∧ ∀ k, Integrable k .haar →
      ops a φ w ξ n (fun h => ∫ y, k y * Γ y h ∂.haar) 1 = ∫ y, k y * ops a φ w ξ n (Γ y) 1 ∂.haar := by
  cases n with
  | zero => exact ⟨⟨hc.uncurry_right 1, C, fun y => hb y 1⟩, fun _ _ => rfl⟩
  | succ n =>
    obtain ⟨κ, h, e⟩ := ops_ker hi n
    have e' (y) : ops a φ w ξ (n + 1) (Γ y) 1 = ∫ x, κ x * Γ y x ∂.haar := by
      rw [e _ ⟨hc.uncurry_left y, C, hb y⟩]; simp only [act, one_mul]
    simp only [e']
    refine ⟨boundedContinuous_integral_mul_kernel h (Γ := fun x y => Γ y x) (hc.comp continuous_swap) fun _ _ => hb _ _, fun k hk => ?_⟩
    rw [e _ (boundedContinuous_integral_mul_kernel hk hc hb)]
    simp only [act, one_mul, ← integral_const_mul, ← mul_assoc]
    rw [integral_integral_swap ((h.mul_prod hk).mul_bdd (c := C) (hc.comp continuous_swap).aestronglyMeasurable (.of_forall fun _ => hb _ _))]
    simp only [mul_comm (κ _)]

theorem ker_eq_ker_zero_mul_psi_trace (ξ : Mat r r E) (y : GA r E) : ker c φ w ξ y = ker c φ w 0 y * psi (ξ * y.1).trace := by
  simp only [ker, zero_mul, trace_zero, AddChar.map_zero_eq_one, Circle.coe_one]; ring

theorem mem_one {κ : GA r E} (h : compArch κ = 1) (h' : ∀ v, comp v κ ∈ maximalCompact r v) : κ ∈ Spectrum.principal r 1 E := by
  have := CuspClassStability.fin_mem (mem_unitsOff.2 fun v _ => h' v : κ ∈ unitsOff r ∅)
  rwa [h, map_one, inv_one, one_mul] at this

theorem at_one {v : Place E} {x} (hx : x ∈ maximalCompact r v) : matrixAt v x ∈ Spectrum.principal r 1 E :=
  mem_one (compArch_matrixAt x) fun u => by
    by_cases e : u = v
    · subst e; rwa [comp_matrixAt]
    · rw [comp_matrixAt_ne e]; exact one_mem _

theorem ker_right {κ : GA r E} (hκ : κ ∈ Spectrum.principal r 1 E) (x : GA r E) : ker c φ w 0 (x * κ) = ker c φ w 0 x := by
  have hu := principal_unit hκ
  have r2 : realMat (x * κ).1 = realMat x.1 := real_congr (by rw [map_mul, (Spectrum.mem_principal.1 hκ).1, mul_one])
  unfold ker
  rw [(chi_mul c hu x).2, Grand.Jacquet.power_mul, CuspClassStability.power_principal hκ, KernelSupportBounds.cell_eq, KernelSupportBounds.cell_eq, (int_iff hu x).2, r2, mul_one, zero_mul, zero_mul]

theorem ker_K {v : Place E} (hv : c v = 0) {ξ : Mat r r E} {y : GA r E} (h : ker c φ w ξ y ≠ 0) : comp v y ∈ maximalCompact r v := by
  have h1 : ∀ i j, ‖(comp v y).1 i j‖ ≤ 1 := fun i j => (ker_supp h).1 i j v
  have h2 : chi c y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  obtain ⟨T, h3, h4⟩ := ((eventually_unitsOff y).and (eventually_ge_atTop {v})).exists
  rw [MatrixEulerProduct.chi_eq h3] at h2
  have h5 := Finset.prod_ne_zero_iff.1 h2 v (h4 (Finset.mem_singleton_self v))
  have d := LocalHaarMeasure.det_ne (comp v y)
  have h6 := MatrixEulerProduct.ord_nonneg d (LocalHaarMeasure.norm_det_le _ h1)
  have h7 : (ordAt (comp v y).1.det).toNat = 0 := by_contra fun e => h5 (by rw [hv, zero_pow e])
  refine LocalHaarMeasure.mem_K.2 ⟨h1, ?_⟩
  rw [FinitePlaceFourierBounds.norm_ord d, show ordAt (comp v y).1.det = 0 by omega]; simp

theorem IsOff.at (ho : IsOff S o) {v : Place E} (hv : v ∈ S) (x) : o (matrixAt v x) = 1 :=
  GA.ext (by rw [ho.arch, compArch_matrixAt, map_one]) fun u => by
    rw [ho.fin, map_one]; split_ifs with e; exacts [rfl, comp_matrixAt_ne (fun d : u = v => e (d ▸ hv)) _]

theorem IsOff.comm (ho : IsOff S o) {x : GA r E} (h : compArch x = 1) (h' : ∀ v ∉ S, comp v x = 1) (y) : x * o y = o y * x :=
  GA.ext (by simp [h]) fun v => by
    by_cases e : v ∈ S
    · simp [ho.fin, e]
    · simp [h' v e]

theorem IsOff.dual (ho : IsOff S o) (y) : o (dual y) = dual (o y) :=
  GA.ext (by rw [ho.arch, compArch_dual, compArch_dual, ho.arch]) fun v => by
    rw [ho.fin, comp_dual, comp_dual, ho.fin]; split_ifs <;> simp

theorem IsOff.detPos (ho : IsOff S o) {y : GA r E} (h : ∀ v ∈ S, comp v y ∈ maximalCompact r v) : detPos (o y) = detPos y := by
  have := detPos_principal (mem_one (κ := (o y)⁻¹ * y) (by simp [ho.arch]) fun v => by
    by_cases e : v ∈ S
    · simpa [ho.fin, e] using h v e
    · simp [ho.fin, e])
  rw [detPos_mul, detPos_inv] at this; linarith

theorem cut_one {v : Place E} {H : GA r E → ℂ} (hH : Integrable H .haar) (h1 : ∀ y, H y ≠ 0 → comp v y ∈ maximalCompact r v)
    (h2 : ∀ y, ∀ x ∈ maximalCompact r v, H (y * matrixAt v x) = H y) {U : Set (GL (Fin r) (Loc v))} (hU : MeasurableSet U)
    (hK : U ⊆ maximalCompact r v) : ∫ y, (comp v ⁻¹' U).indicator H y ∂.haar = (muAt r v).real U * ∫ y, H y ∂.haar := by
  have hi := hH.indicator (hU.preimage (continuous_comp (v := v)).measurable)
  have h3 := integral_map (MatrixEulerProduct.split' (r := r) (v := v)).measurable.aemeasurable
    ((MatrixEulerProduct.split' (r := r) (v := v)).map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [MatrixEulerProduct.split'.map_eq] at h3
  rw [h3, integral_congr_ae (g := fun p => H p.1 * U.indicator 1 p.2), integral_prod_mul, integral_indicator hU,
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := H) fun y hy => ?_, mul_comm]
  · simp
  · exact by_contra fun e => hy (h1 y e)
  filter_upwards [MatrixEulerProduct.ae_K] with p hp
  have e : comp v (p.1 * matrixAt v ((comp v p.1)⁻¹ * p.2)) = p.2 := by rw [map_mul, comp_matrixAt, mul_inv_cancel_left]
  by_cases m : p.2 ∈ U
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem (by rwa [Set.mem_preimage, e]), h2 _ _ (mul_mem (inv_mem hp) (hK m))]; simp
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (by rwa [Set.mem_preimage, e]), mul_zero]

theorem cut_all {H : GA r E → ℂ} (hH : Integrable H .haar) {U : ∀ v : Place E, Set (GL (Fin r) (Loc v))} (hU : ∀ v, MeasurableSet (U v))
    (hK : ∀ v, U v ⊆ maximalCompact r v) (h1 : ∀ v ∈ S, ∀ y, H y ≠ 0 → comp v y ∈ maximalCompact r v)
    (h2 : ∀ v ∈ S, ∀ y, ∀ x ∈ maximalCompact r v, H (y * matrixAt v x) = H y) :
    ∫ y, {y | ∀ v ∈ S, comp v y ∈ U v}.indicator H y ∂.haar = (∏ v ∈ S, (muAt r v).real (U v) : ℝ) * ∫ y, H y ∂.haar := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    have m : MeasurableSet {y : GA r E | ∀ v ∈ S, comp v y ∈ U v} := by
      simp only [Set.ofPred_forall]
      exact S.measurableSet_biInter fun v _ => (hU v).preimage continuous_comp.measurable
    have := cut_one (hH.indicator m) (fun y hy => h1 u (by simp) y fun e => hy (by simp [Set.indicator, e])) (fun y x hx => by
      have e : ∀ v ∈ S, comp v (y * matrixAt u x) = comp v y := fun v hv => by
        rw [map_mul, comp_matrixAt_ne (fun d : v = u => hu (d ▸ hv)), mul_one]
      have e' : (∀ v ∈ S, comp v (y * matrixAt u x) ∈ U v) ↔ ∀ v ∈ S, comp v y ∈ U v := forall₂_congr fun v hv => by rw [e v hv]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h2 u (by simp) y x hx, e']) (hU u) (hK u)
    rw [ih (fun v hv => h1 v (by simp [hv])) (fun v hv => h2 v (by simp [hv])), Set.indicator_indicator] at this
    rw [Finset.prod_insert hu, Complex.ofReal_mul, mul_assoc, ← this]
    congr 1; funext y; congr 1; ext y; simp

end GeneralLinearForms.Steinberg.SecondSupremumBound
