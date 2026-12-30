import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ConvolutionAction
import Gln.GaussianModel.Foundations.Ideles.BoxRadius

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace KernelSupportBounds

def Int' (X : Mat r r E) : Prop := ∀ i j, X i j ∈ integral E

theorem Int'.mul {X Y : Mat r r E} (hX : Int' X) (hY : Int' Y) : Int' (X * Y) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun l _ => mul_mem (hX _ _) (hY _ _)

theorem Int'.det {X : Mat r r E} (hX : Int' X) : Matrix.det X ∈ integral E := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hX _ _)

theorem Int'.adjugate {X : Mat r r E} (hX : Int' X) : Int' (Matrix.adjugate X) := fun i j => by
  rw [Matrix.adjugate_apply]
  refine Int'.det fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact hX _ _

theorem cell_eq (φ : RealMat r r E → ℂ) (X : Mat r r E) : cellTest φ ∅ 1 0 X = if Int' X then φ (realMat X) else 0 := by
  unfold cellTest
  congr 1
  simp [Grand.Jacquet.InCell, Int', mem_integral]

theorem of_real (x : GA r E) : Matrix.of (realMat x.1).curry = (compArch x).1 := rfl

theorem real_congr {x y : GA r E} (h : compArch x = compArch y) : realMat x.1 = realMat y.1 := by
  ext1 p
  have := congrArg (fun z : GL (Fin r) _ => z.1 p.1 p.2) h
  exact this

theorem arch_det (x : GA r E) : arch x.1.det = (compArch x).1.det := by
  rw [RingHom.map_det]; rfl

theorem unit_int {κ : GA r E} (h : κ ∈ unitsOff r ∅) : Int' κ.1 := fun i j => (mem_unitsOff_empty.1 h i j).1

theorem det_inv (κ : GA r E) : κ.1.det * κ⁻¹.1.det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]

theorem val_det {κ : GA r E} (h : κ ∈ unitsOff r ∅) (v : Place E) : Valued.v (ev v κ.1.det) = 1 := by
  have h1 := (mem_integral.1 (unit_int h).det) v
  have h2 := (mem_integral.1 (unit_int (inv_mem h)).det) v
  rw [← zpow_zero (pnorm v : ℝ), norm_le_zpow_iff, WithZero.exp_zero] at h1 h2
  have h3 : Valued.v (ev v κ.1.det) * Valued.v (ev v κ⁻¹.1.det) = 1 := by
    rw [← map_mul, ← map_mul, det_inv, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = _ := h3.symm
    _ ≤ Valued.v (ev v κ.1.det) * 1 := by gcongr
    _ = _ := mul_one _

theorem chi_mul (c : Place E → ℂ) {κ : GA r E} (h : κ ∈ unitsOff r ∅) (x : GA r E) :
    chi c (κ * x) = chi c x ∧ chi c (x * κ) = chi c x := by
  constructor <;> simp only [chi, ordAt, Units.val_mul, Matrix.det_mul, map_mul, val_det h, one_mul, mul_one]

theorem continuous_chi (c : Place E → ℂ) : Continuous (chi c : GA r E → ℂ) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ ((unitsOff r ∅ : Subgroup (GA r E)) : Set (GA r E)) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_unitsOff.mem_nhds (by simp))
  filter_upwards [this] with y hy
  rw [← (chi_mul c hy x).2, mul_inv_cancel_left]

theorem norm_chi {c : Place E → ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (x : GA r E) : ‖chi c x‖ ≤ 1 := by
  refine finprod_induction (fun z : ℂ => ‖z‖ ≤ 1) (by simp) (fun a b ha hb => ?_) fun v => ?_
  · rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc v)

theorem principal_unit {m : ℕ} {κ : GA r E} (h : κ ∈ Spectrum.principal r m E) : κ ∈ unitsOff r ∅ :=
  mem_unitsOff.2 fun v _ => Spectrum.comp_mem h v

theorem detPos_principal {m : ℕ} {κ : GA r E} (h : κ ∈ Spectrum.principal r m E) : detPos κ = 0 := by
  have h1 : detNorm κ = 1 := by
    rw [detNorm_apply, inorm_eq, Matrix.GeneralLinearGroup.val_det_apply, arch_det, (Spectrum.mem_principal.1 h).1]
    have (v : Place E) : ‖ev v κ.1.det‖ = 1 := by
      rw [norm_eq_zpow (n := 0) (by rw [val_det (principal_unit h), WithZero.exp_zero]), zpow_zero]
    simp [this]
  have := log_detNorm κ
  rw [h1, Real.log_one] at this
  linarith

theorem int_iff {κ : GA r E} (h : κ ∈ unitsOff r ∅) (x : GA r E) :
    (Int' (κ * x).1 ↔ Int' x.1) ∧ (Int' (x * κ).1 ↔ Int' x.1) := by
  refine ⟨⟨fun H => ?_, fun H => (unit_int h).mul H⟩, ⟨fun H => ?_, fun H => H.mul (unit_int h)⟩⟩
  · have := (unit_int (inv_mem h)).mul H
    rwa [← Units.val_mul, inv_mul_cancel_left] at this
  · have := H.mul (unit_int (inv_mem h))
    rwa [← Units.val_mul, mul_inv_cancel_right] at this

theorem psi_small {m : ℕ} {ξ A X : Mat r r E} (hξ : Fits m ξ) (hA : ∀ i j, A i j ∈ Spectrum.multiple m E) (hX : Int' X) :
    psi (ξ * A * X).trace = 1 := by
  have : (ξ * A * X).trace ∈ Spectrum.multiple 1 E := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine sum_mem fun i _ => sum_mem fun j _ => sum_mem fun l _ => ?_
    obtain ⟨h0, h1⟩ := Spectrum.mem_multiple.1 (hA l j)
    refine Spectrum.mem_multiple.2 ⟨by simp [h0], fun v => ?_⟩
    have h2 := mem_integral.1 (hξ i l) v
    have h3 := mem_integral.1 (hX j i) v
    simp only [map_mul, norm_mul, map_natCast, Nat.cast_one, norm_one] at h2 ⊢
    refine mul_le_one₀ (le_trans ?_ h2) (norm_nonneg _) h3
    rw [mul_comm]; gcongr; exact h1 v
  obtain ⟨h0, h1⟩ := Spectrum.mem_multiple.1 this
  exact psi_finite h0 (mem_integral.2 fun v => by simpa using h1 v)

theorem exists_fits (ξ : Mat r r E) : ∃ m ≠ 0, Fits m ξ := by
  obtain ⟨N, h0, h⟩ := exists_denominator_compact (Set.finite_range fun p : Fin r × Fin r => ξ p.1 p.2).isCompact
  exact ⟨N, h0, fun i j => h _ ⟨(i, j), rfl⟩⟩

theorem ker_level (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) (ξ : Mat r r E) :
    ∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ x, ker c φ R ξ (κ * x) = ker c φ R ξ x ∧ ker c φ R ξ (x * κ) = ker c φ R ξ x := by
  obtain ⟨m, h0, hm⟩ := exists_fits ξ
  refine ⟨m, h0, fun κ hκ x => ?_⟩
  have hu := principal_unit hκ
  have ha := (Spectrum.mem_principal.1 hκ).1
  have hA : ∀ i j, (κ.1 - 1) i j ∈ Spectrum.multiple m E := hκ.1
  have hp : power R κ = 1 := by simp [power, detPos_principal hκ]
  have r1 : realMat (κ * x).1 = realMat x.1 := real_congr (by rw [map_mul, ha, one_mul])
  have r2 : realMat (x * κ).1 = realMat x.1 := real_congr (by rw [map_mul, ha, mul_one])
  unfold ker
  rw [(chi_mul c hu x).1, (chi_mul c hu x).2, Grand.Jacquet.power_mul, Grand.Jacquet.power_mul, hp, cell_eq, cell_eq, cell_eq,
    (int_iff hu x).1, (int_iff hu x).2, r1, r2, one_mul, mul_one]
  split_ifs with hx
  · have e1 : (ξ * (κ * x).1).trace = (ξ * x.1).trace + (ξ * (κ.1 - 1) * x.1).trace := by
      rw [← Matrix.trace_add, Units.val_mul]; congr 1; noncomm_ring
    have e2 : (ξ * (x * κ).1).trace = (ξ * x.1).trace + (ξᵀ * (κ.1 - 1)ᵀ * x.1ᵀ).trace := by
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm _ ξ,
        ← Matrix.trace_add, Units.val_mul]; congr 1; noncomm_ring
    rw [e1, e2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, psi_small hm hA hx,
      psi_small (ξ := ξᵀ) (A := (κ.1 - 1)ᵀ) (X := x.1ᵀ) (fun i j => hm j i) (fun i j => hA j i) (fun i j => hx j i), mul_one]
    exact ⟨rfl, rfl⟩
  · simp

theorem rapid_cell {φ : RealMat r r E → ℂ} (hφ : Bump φ) : Grand.Edge.IsRapid (cellTest φ ∅ 1 (0 : Mat r r E)) :=
  (Grand.Jacquet.bruhat_cellTest (S := ∅) (A := 0) (fun v _ i j => by simp) one_pos (hφ.2.1.toSchwartzMap hφ.1)).rapid

theorem continuous_ker (c : Place E → ℂ) {φ : RealMat r r E → ℂ} (hφ : Bump φ) (R : ℂ) (ξ : Mat r r E) :
    Continuous (ker c φ R ξ) := by
  refine ((((rapid_cell hφ).continuous.comp Units.continuous_val).mul ?_).mul (continuous_chi c)).mul
    (Grand.Edge.continuous_power R)
  exact continuous_coe_psi.comp (continuous_const.matrix_mul Units.continuous_val).matrix_trace

theorem norm_ker {c : Place E → ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (φ : RealMat r r E → ℂ) (R : ℂ) (ξ : Mat r r E) (x : GA r E) :
    ‖ker c φ R ξ x‖ ≤ ‖power R x * cellTest φ ∅ 1 0 x.1‖ := by
  unfold ker
  simp only [norm_mul, Circle.norm_coe, mul_one]
  rw [mul_comm]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_chi hc x)

theorem ker_supp {c : Place E → ℂ} {φ : RealMat r r E → ℂ} {R : ℂ} {ξ : Mat r r E} {x : GA r E} (h : ker c φ R ξ x ≠ 0) :
    Int' x.1 ∧ realMat x.1 ∈ tsupport φ := by
  have : cellTest φ ∅ 1 0 x.1 ≠ 0 := fun h0 => h (by simp [ker, h0])
  rw [cell_eq] at this
  split_ifs at this with hx
  · exact ⟨hx, subset_tsupport _ this⟩
  · exact absurd rfl this

theorem continuous_matrixOf_curry : Continuous fun y : RealMat r r E => Matrix.of y.curry :=
  continuous_matrix fun i j => continuous_apply (i, j)

theorem at_entries {X R : Type} [TopologicalSpace X] [TopologicalSpace R] {F : X → Matrix (Fin r) (Fin r) R} {y : X}
    (h : ContinuousAt F y) : ContinuousAt (fun y (p : Fin r × Fin r) => F y p.1 p.2) y :=
  continuousAt_pi.2 fun p => continuousAt_pi.1 (continuousAt_pi.1 h p.1) p.2

theorem exists_bound {φ : RealMat r r E → ℂ} (hφ : Bump φ) : ∃ ρ ≥ (1 : ℝ), ∀ x : GA r E, realMat x.1 ∈ tsupport φ →
    ‖arch x.1.det‖ ≤ ρ ∧ ∀ i j, ‖arch (x.1 i j)‖ ≤ ρ ∧ ‖arch (x⁻¹.1 i j)‖ ≤ ρ := by
  have hc : ContinuousOn (fun y : RealMat r r E => ((Matrix.of y.curry).det, y, fun p : Fin r × Fin r => (Matrix.of y.curry)⁻¹ p.1 p.2))
      (tsupport φ) := by
    refine continuous_matrixOf_curry.matrix_det.continuousOn.prodMk (continuousOn_id.prodMk fun y hy => ?_)
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 (hφ.2.2 y hy)
    have h1 : ContinuousAt (fun y : RealMat r r E => (Matrix.of y.curry)⁻¹) y :=
      ContinuousAt.comp (f := fun y : RealMat r r E => Matrix.of y.curry)
        (continuousAt_matrix_inv _ (hu ▸ NormedRing.inverse_continuousAt u)) continuous_matrixOf_curry.continuousAt
    exact (at_entries h1).continuousWithinAt
  obtain ⟨ρ, hρ⟩ := hφ.2.1.isCompact.exists_bound_of_continuousOn hc
  refine ⟨max ρ 1, le_max_right _ _, fun x hx => ?_⟩
  have h := (hρ _ hx).trans (le_max_left ρ 1)
  replace h := (norm_prod_le_iff.1 h).imp_right norm_prod_le_iff.1
  refine ⟨by rw [arch_det]; exact h.1, fun i j => ⟨(norm_le_pi_norm (realMat x.1) (i, j)).trans h.2.1, ?_⟩⟩
  refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ (i, j)).trans h.2.2)
  simp only [of_real]
  rw [← Matrix.coe_units_inv, ← map_inv]; rfl

theorem exists_den {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, N ≠ 0 ∧ ∀ (v : Place E) (y : Loc v), δ ≤ ‖y‖ → ‖(N : Loc v)‖ ≤ ‖y‖ := by
  obtain ⟨M, hM⟩ := exists_nat_gt δ⁻¹
  have hf : {v : Place E | pnorm v ≤ M}.Finite := by
    have := finite_pnorm_le (K := E) M
    exact this.subset fun v hv => by simpa using hv
  obtain ⟨N, h0, hN⟩ := exists_nat_small hf.toFinset (ε := fun _ => δ) fun _ => hδ
  refine ⟨N, h0, fun v y hy => ?_⟩
  by_cases h1 : ‖y‖ < 1
  · refine (hN v ?_).le.trans hy
    have h2 := hy.trans (norm_lt_one_iff.1 h1)
    have h3 : (pnorm v : ℝ) ≤ δ⁻¹ := (le_inv_comm₀ hδ (pnorm_pos v)).1 h2
    simpa using (Nat.cast_le (α := ℝ)).1 (h3.trans hM.le)
  · exact (norm_nat_le v N).trans (not_lt.1 h1)

theorem supp_low {φ : RealMat r r E → ℂ} (hφ : Bump φ) : ∃ C : ℝ, ∀ x : GA r E, Int' x.1 → realMat x.1 ∈ tsupport φ → -C ≤ detPos x := by
  obtain ⟨ρ, -, h⟩ := exists_bound hφ
  refine ⟨ρ ^ Module.finrank ℚ E, fun x hx hx' => ?_⟩
  have := inorm_le (x := Matrix.GeneralLinearGroup.det x) (r := ρ) ⟨(h x hx').1, hx.det⟩ ∅
  rw [← detNorm_apply, detNorm_eq_exp, Finset.prod_empty, mul_one] at this
  linarith [Real.add_one_le_exp (-detPos x)]

theorem supp_compact {φ : RealMat r r E → ℂ} (hφ : Bump φ) (t : ℝ) :
    ∃ Ω, IsCompact Ω ∧ ∀ x : GA r E, Int' x.1 → realMat x.1 ∈ tsupport φ → detPos x ≤ t → x ∈ Ω := by
  obtain ⟨ρ, hρ, h⟩ := exists_bound hφ
  have hd : 0 < ρ ^ Module.finrank ℚ E := by positivity
  obtain ⟨N, h0, hN⟩ := exists_den (E := E) (δ := Real.exp (-t) / ρ ^ Module.finrank ℚ E) (by positivity)
  have hZ : IsCompact {X : Matrix (Fin r) (Fin r) (Adele E) | ∀ i j, (N : Adele E) * X i j ∈ cube E (N * ρ)} := by
    have := isCompact_univ_pi fun _ : Fin r => isCompact_univ_pi fun _ : Fin r => isCompact_nat_mul (F := E) h0 (N * ρ)
    refine (Set.ext fun X => ?_ : _ = {X : Fin r → Fin r → Adele E | ∀ i j, (N : Adele E) * X i j ∈ cube E (N * ρ)}) ▸ this
    simp [Set.mem_pi]
  refine ⟨_, Bessel.isCompact_units hZ, fun x hx hx' ht => ⟨fun i j => ⟨?_, mul_mem (natCast_mem _ _) (hx i j)⟩, fun i j => ⟨?_, ?_⟩⟩⟩
  · rw [norm_arch_nat_mul]; gcongr; exact ((h x hx').2 i j).1
  · rw [norm_arch_nat_mul]; gcongr; exact ((h x hx').2 i j).2
  · refine mem_integral.2 fun v => ?_
    have h1 := inorm_le (x := Matrix.GeneralLinearGroup.det x) (r := ρ) ⟨(h x hx').1, hx.det⟩ {v}
    rw [← detNorm_apply, detNorm_eq_exp, Finset.prod_singleton, Matrix.GeneralLinearGroup.val_det_apply] at h1
    have h2 := hN v (ev v x.1.det) (by
      rw [div_le_iff₀ hd, mul_comm]; exact (Real.exp_le_exp.2 (by linarith)).trans h1)
    have h3 : x.1.det * x⁻¹.1 i j = x.1.adjugate i j := by
      have : x.1.adjugate = x.1.det • x⁻¹.1 := by
        rw [← Matrix.mul_one x.1.adjugate, ← Units.val_one, ← mul_inv_cancel x, Units.val_mul, ← Matrix.mul_assoc,
          Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [this]; rfl
    have h4 := mem_integral.1 (hx.adjugate i j) v
    rw [← h3, map_mul, norm_mul] at h4
    rw [map_mul, norm_mul, map_natCast]
    exact le_trans (by gcongr) h4

theorem good_ker (hr : 1 ≤ r) {φ : RealMat r r E → ℂ} {R : ℝ} (hφ : Bump φ) (hR : r < R) :
    ∃ C ≥ 0, ∀ c ξ, (∀ v, ‖c v‖ ≤ 1) → Good C (ker c φ R ξ) := by
  have : NeZero r := ⟨by omega⟩
  have hi := Grand.Jacquet.integrable_power (z := R) (rapid_cell hφ) (by simpa using hR)
  obtain ⟨C, hC⟩ := supp_low hφ
  refine ⟨max C (∫ x : GA r E, ‖power R x * cellTest φ ∅ 1 0 x.1‖ ∂.haar),
    le_max_of_le_right (integral_nonneg fun _ => norm_nonneg _), fun c ξ hc =>
    ⟨continuous_ker c hφ _ _, ?_, ker_level _ _ _ _, fun x hx => ?_, fun t => ?_⟩⟩
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rw [ofReal_integral_norm_eq_lintegral_enorm hi]
    exact lintegral_mono fun x => enorm_le_iff_norm_le.2 (norm_ker hc φ R ξ x)
  · have := hC x (ker_supp hx).1 (ker_supp hx).2
    linarith [le_max_left C (∫ x : GA r E, ‖power R x * cellTest φ ∅ 1 0 x.1‖ ∂.haar)]
  · obtain ⟨Ω, h1, h2⟩ := supp_compact hφ t
    exact ⟨Ω, h1, fun x hx => h2 x (ker_supp hx).1 (ker_supp hx).2⟩

end KernelSupportBounds

end GeneralLinearForms.Arcs
