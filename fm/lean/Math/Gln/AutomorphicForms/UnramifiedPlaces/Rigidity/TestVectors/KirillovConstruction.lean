import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.KirillovModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)
open GeneralLinearForms.Arcs (intAt muAt s_haar)

namespace WhittakerRestrictionsSpan
variable {n r : ℕ} {v : Pl ℚ}

def ps (v : Pl ℚ) (x : v.adicCompletion ℚ) : ℂ := psi (RankinSelbergDefinitions.ev v x)
theorem ps_add (x y : v.adicCompletion ℚ) : ps v (x + y) = ps v x * ps v y := by
  rw [ps, Proofs₂.CompactAveragingTheorem.ev_add (adelic_analysis_basis_statement ℚ), (adelic_analysis_additive_character ℚ).1]; rfl
theorem ps_ne (x : v.adicCompletion ℚ) : ps v x ≠ 0 := fun h => by
  have := (adelic_analysis_additive_character ℚ).2.1 (RankinSelbergDefinitions.ev v x)
  rw [show psi (RankinSelbergDefinitions.ev v x) = 0 from h, norm_zero] at this
  exact zero_ne_one this
theorem ps_int (L : St_local) {x : v.adicCompletion ℚ} (h : ‖x‖ ≤ 1) : ps v x = 1 := by
  have := (L.dual v x).2 h 1 (by simp)
  rwa [mul_one] at this
theorem ps_lc (L : St_local) : IsLocallyConstant (ps v) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  rw [← add_sub_cancel x y, ps_add, ps_int L (x := y - x) (mem_closedBall_iff_norm.1 hy), mul_one]
theorem ps_sep (x y : v.adicCompletion ℚ) (h : ∀ t, ps v (-(x * t)) = ps v (-(y * t))) : x = y := by
  by_contra c
  obtain ⟨δ, ϖ, l⟩ := existsLocalLevelsAndUniformisers_holds ℚ
  obtain ⟨z, -, hz⟩ := (l v).1.2
  have d : x - y ≠ 0 := sub_ne_zero.2 c
  have := h ((δ v).val * z / (x - y))
  rw [show -(y * ((δ v).val * z / (x - y))) = -(x * ((δ v).val * z / (x - y))) + (δ v).val * z by field_simp; ring, ps_add] at this
  exact hz ((mul_eq_left₀ (ps_ne _)).1 this.symm)

theorem lc_of {U : Set (AdicGeneralLinear v n)} (hU : U ∈ 𝓝 1) {W : AdicGeneralLinear v n → ℂ} (h : ∀ x ∈ U, ∀ g, W (g * x) = W g) : IsLocallyConstant W :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ U := (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by rwa [inv_mul_cancel])
    filter_upwards [this] with y hy
    rw [← h _ hy x, mul_inv_cancel_left]
theorem princ_nhds (L : St_local) (m : ℕ) : princ v n m ∈ 𝓝 1 :=
  (L.grp v n m _ (by simp)).2.1.mem_nhds ⟨one_mem _, by simp⟩

theorem isUp {K : Type} [Field K] (r : ℕ) : Up (up r.le_succ : GL (Fin r) K →* GL (Fin (r + 1)) K) := by
  have e (h : GL (Fin r) K) : (up r.le_succ h).val = 1 + inc K (r + 1) r * (h.val - 1) * (inc K (r + 1) r)ᵀ := rfl
  have l (c : Fin r) : (r = c.val) = False := eq_false c.2.ne'
  refine ⟨fun h a b => ?_, fun h a => ?_, fun h b => ?_, fun h => ?_⟩ <;>
    simp [e, inc, mul_apply, one_apply, Fin.val_inj, l, last_eq_castSucc_eq_false]

theorem continuous_transposeInverse₃ : Continuous (transposeInverse₃ : AdicGeneralLinear v n → AdicGeneralLinear v n) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

theorem whittaker_wl_mul_tinv {W : AdicGeneralLinear v n → ℂ} (h : Steinberg.IsLocalWhittakerFunction v W) : IsWhittakerFunction (fun x => ps v (-x)) fun g => W (wl n * transposeInverse₃ g) := fun y g hy => by
  obtain ⟨h1, -, h3, h4, -⟩ := converseParameterLists_wl_holds (v.adicCompletion ℚ) n
  have := h _ (wl n * transposeInverse₃ g) (h4 y hy).1
  rw [(h4 y hy).2, mul_assoc, ← mul_assoc (wl n) (wl n), h3, one_mul, mul_assoc, ← (h1 y g).1] at this
  exact this

end WhittakerRestrictionsSpan
open WhittakerRestrictionsSpan

theorem s_kirillov (L : St_local) : St_kirillov := by
  rintro r - v k W m ⟨hk, W', m', hW', fx', ne⟩ hW fx h0
  obtain ⟨hh, -⟩ := (s_haar (E := ℚ)).haar r v
  obtain ⟨a1, -, a3, -, a5, -⟩ := converseParameterLists_wl_holds (v.adicCompletion ℚ) (r + 1)
  obtain ⟨b1, -, b3, -⟩ := converseParameterLists_wl_holds (v.adicCompletion ℚ) r
  simp only [(s_haar (E := ℚ)).int] at ne ⊢
  obtain ⟨g, hg⟩ := dual (ψ := fun x => ps v (-x)) ((ps_lc L).comp_continuous continuous_neg) ps_sep (fun r => up r.le_succ) isUp (whittaker_wl_mul_tinv hW)
    ((lc_of (princ_nhds L m) fx).comp_continuous (continuous_const.mul continuous_transposeInverse₃)) (fun c => h0 (funext fun g => by
      have := congrFun c (transposeInverse₃ (wl (r + 1) * g))
      rwa [(a1 _ 1).2.1, ← mul_assoc, a3, one_mul] at this)) (whittaker_wl_mul_tinv hW')
    ((lc_of (princ_nhds L m') fx').comp_continuous (continuous_const.mul continuous_transposeInverse₃)) (muAt r v) (κ := fun x => conj (k x))
    (continuous_conj.comp hk.1.continuous) (hk.2.comp_left (g := conj) (map_zero _)) (j := fun x => transposeInverse₃ (wl r * x⁻¹))
    (continuous_transposeInverse₃.comp (continuous_const.mul continuous_inv)) (by simpa only [(b1 _ 1).2.1, ← mul_assoc, b3, one_mul] using ne)
  refine ⟨transposeInverse₃ g, ?_⟩
  simpa only [(a1 _ g).1, a5, (b1 _ 1).2.1, map_mul, cyc, mul_assoc] using hg

namespace WhittakerRestrictionsSpan
variable {n r : ℕ} {v : Pl ℚ}

structure IsCompactOpenType (J : Subgroup (AdicGeneralLinear v n)) (χ : AdicGeneralLinear v n → ℂ) : Prop where
  mul : ∀ x ∈ J, ‖χ x‖ = 1 ∧ ‖x.val.det‖ = 1 ∧ ∀ y ∈ J, χ (x * y) = χ x * χ y
  cpt : IsCompact (J : Set (AdicGeneralLinear v n))
  opn : IsOpen {x | x ∈ J ∧ χ x = 1}
  uni : ∀ y ∈ J, Uni y → χ y = psi (RankinSelbergDefinitions.ev v (sup 0 y))

theorem Ty_KO_one (L : St_local) : IsCompactOpenType (KO v n) fun _ => 1 := by
  refine ⟨fun x hx => ⟨norm_one, Proofs₂.CayleyDeterminantNorm.norm_det_eq_one_of_mem_maximalCompact₅ hx, by simp⟩, RamanujanBound.Cusp.Bounded.isCompact_maximalCompact,
    (congrArg IsOpen (Set.ext fun _ => and_iff_left rfl)).mpr (RamanujanBound.Cusp.Bounded.isOpen_maximalCompact : IsOpen (KO v n : Set (AdicGeneralLinear v n))), fun y hy _ => (ps_int L ?_).symm⟩
  have B := (adelic_analysis_basis_statement ℚ).nrm v
  refine (B _).1.2 (sum_mem fun a _ => sum_mem fun b _ => ?_)
  split_ifs
  exacts [(B _).1.1 (((adelicAnalysis_aux_three_holds ℚ n).ko v y).1 hy a b).1, zero_mem _]

def tk (J : Subgroup (AdicGeneralLinear v n)) (χ : AdicGeneralLinear v n → ℂ) (x : AdicGeneralLinear v n) : ℂ := if x ∈ J then conj (χ x) else 0
def nk (J : Subgroup (AdicGeneralLinear v n)) (χ : AdicGeneralLinear v n → ℂ) (ν : AdicGeneralLinear v n →₀ ℂ) (x : AdicGeneralLinear v n) : ℂ := ∑ y ∈ ν.support, ν y * tk J χ (y⁻¹ * x)
def adj (κ : AdicGeneralLinear v n → ℂ) (x : AdicGeneralLinear v n) : ℂ := conj (κ x⁻¹)

theorem step_adj {κ : AdicGeneralLinear v n → ℂ} (h : Step κ) : Step (adj κ) :=
  ⟨(h.1.comp_continuous continuous_inv).comp conj, (h.2.comp_homeomorph (Homeomorph.inv _)).comp_left (g := conj) (map_zero _)⟩
theorem step_int {κ F : AdicGeneralLinear v n → ℂ} (h : Step κ) (hF : Continuous F) : Integrable (fun x => κ x * F x) (muAt n v) := by
  obtain ⟨hh, -⟩ := (s_haar (E := ℚ)).haar n v
  exact (h.1.continuous.mul hF).integrable_of_hasCompactSupport h.2.mul_right
theorem cont_jFin : Continuous (finitePlaceEmbedding v : AdicGeneralLinear v n → G ℚ n) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map ((adelic_analysis_basis_statement ℚ).cont.2.2 v).2))

namespace IsCompactOpenType
variable {J : Subgroup (AdicGeneralLinear v n)} {χ : AdicGeneralLinear v n → ℂ} (T : IsCompactOpenType J χ)
include T

theorem cj {x} (hx : x ∈ J) : conj (χ x) * χ x = 1 := by rw [conj_mul', (T.mul x hx).1]; simp
theorem one : χ 1 = 1 := by
  have a := (T.mul 1 J.one_mem).2.2 1 J.one_mem
  have b := T.cj J.one_mem
  rw [mul_one] at a
  rw [← one_mul (χ 1), ← b, mul_assoc, ← a]
theorem inv {x} (hx : x ∈ J) : χ x⁻¹ = conj (χ x) := by
  rw [← one_mul (χ x⁻¹), ← T.cj hx, mul_assoc, ← (T.mul x hx).2.2 _ (J.inv_mem hx), mul_inv_cancel, T.one, mul_one]
theorem nhds : {x | x ∈ J ∧ χ x = 1} ∈ 𝓝 1 := T.opn.mem_nhds ⟨J.one_mem, T.one⟩
theorem isOpen : IsOpen (J : Set (AdicGeneralLinear v n)) := J.isOpen_of_mem_nhds (mem_of_superset T.nhds fun _ h => h.1)
theorem step : Step (tk J χ) := by
  refine ⟨lc_of T.nhds fun x hx g => ?_, HasCompactSupport.intro' T.cpt (J.isClosed_of_isOpen T.isOpen) fun x hx => ite_eq_right hx⟩
  simp only [tk, J.mul_mem_cancel_right hx.1]
  split_ifs with h
  · rw [(T.mul g h).2.2 x hx.1, hx.2, mul_one]
  · rfl
theorem adjoint_typeKernel : adj (tk J χ) = tk J χ := funext fun x => by
  simp only [adj, tk, inv_mem_iff]
  split_ifs with h
  · rw [T.inv h, conj_conj]
  · exact map_zero _
theorem norm_det_eq_one_of_typeKernel_ne_zero (x) (h : tk J χ x ≠ 0) : ‖x.val.det‖ = 1 := (T.mul x (by_contra fun c => h (ite_eq_right c))).2.1
theorem eqv (f : Fn n) {y} (hy : y ∈ J) (g) : convolutionAt v (tk J χ) f (g * finitePlaceEmbedding v y) = χ y * convolutionAt v (tk J χ) f g := by
  obtain ⟨hh, -⟩ := (s_haar (E := ℚ)).haar n v
  simp only [convolutionAt, (s_haar (E := ℚ)).int]
  rw [← integral_const_mul, ← integral_mul_left_eq_self (fun x => χ y * (tk J χ x * f (g * finitePlaceEmbedding v x))) y]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [tk, J.mul_mem_cancel_left hy, map_mul, mul_assoc]
  split_ifs with h
  · rw [(T.mul y hy).2.2 x h, map_mul, mul_assoc, ← mul_assoc (χ y), mul_comm (χ y), T.cj hy, one_mul]
  · simp
theorem step_tr (y) : Step fun x => tk J χ (y⁻¹ * x) :=
  ⟨T.step.1.comp_continuous (continuous_const.mul continuous_id), T.step.2.comp_homeomorph (Homeomorph.mulLeft y⁻¹)⟩
theorem step_translatedTypeKernel (ν : AdicGeneralLinear v n →₀ ℂ) : Step (nk J χ ν) := by
  unfold nk
  induction ν.support using Finset.induction_on with
  | empty => simpa using ⟨.const 0, HasCompactSupport.zero⟩
  | insert y s h ih =>
    simp only [Finset.sum_insert h]
    exact ⟨((T.step_tr y).1.comp (ν y * ·)).add ih.1, (T.step_tr y).2.mul_left.add ih.2⟩
theorem norm_det_eq_one_of_translatedTypeKernel {ν : AdicGeneralLinear v n →₀ ℂ} (d : ∀ y ∈ ν.support, ‖y.val.det‖ = 1) (x) (h : adj (nk J χ ν) x ≠ 0) : ‖x.val.det‖ = 1 := by
  obtain ⟨y, hy, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((map_ne_zero _).1 h)
  have a := T.norm_det_eq_one_of_typeKernel_ne_zero _ (right_ne_zero_of_mul e)
  have b : ‖(x * (y * (y⁻¹ * x⁻¹))).val.det‖ = 1 := by simp
  rw [Units.val_mul, det_mul, norm_mul, Units.val_mul, det_mul, norm_mul, a, d y hy] at b
  simpa using b
theorem integral_translatedTypeKernel_mul (ν : AdicGeneralLinear v n →₀ ℂ) {F : AdicGeneralLinear v n → ℂ} (hF : Continuous F) :
    ∫ x, nk J χ ν x * F x ∂muAt n v = ∑ y ∈ ν.support, ν y * ∫ x, tk J χ x * F (y * x) ∂muAt n v := by
  obtain ⟨hh, -⟩ := (s_haar (E := ℚ)).haar n v
  simp only [nk, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun y _ => (step_int (T.step_tr y) hF).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, ← integral_mul_left_eq_self _ y]
  simp only [inv_mul_cancel_left]
theorem convolutionAt_nk_eq_act (ν : AdicGeneralLinear v n →₀ ℂ) {f : Fn n} (hf : Continuous f) : convolutionAt v (nk J χ ν) f = act (ν.mapDomain (finitePlaceEmbedding v)) (convolutionAt v (tk J χ) f) := funext fun g => by
  rw [act, Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  simp only [convolutionAt, (s_haar (E := ℚ)).int]
  rw [T.integral_translatedTypeKernel_mul ν (F := fun x => f (g * finitePlaceEmbedding v x)) (hf.comp (continuous_const.mul cont_jFin))]
  simp only [Finsupp.sum, map_mul, mul_assoc]
theorem generic (L : St_local) (ν : AdicGeneralLinear v n →₀ ℂ) (h : ∀ W : AdicGeneralLinear v n → ℂ, Steinberg.IsLocalWhittakerFunction v W → (∀ x ∈ J, ∀ g, W (g * x) = W g * χ x) → W 1 = 1 →
    (∀ g, W g ≠ 0 → ∃ y, Uni y ∧ y⁻¹ * g ∈ J) → act ν W 1 ≠ 0) : Generic (adj (nk J χ ν)) := by
  obtain ⟨hh, -, hi, -⟩ := (s_haar (E := ℚ)).haar n v
  obtain ⟨W, h1, h2, h3, h4⟩ := ex_type (ps v) ps_add J χ (fun x hx => (T.mul x hx).2.2) T.uni
  obtain ⟨m, hm⟩ := L.nhds v n _ T.nhds
  have fx : ∀ x ∈ {x | x ∈ J ∧ χ x = 1}, ∀ g, W (g * x) = W g := fun x hx g => by rw [h2 x hx.1, hx.2, mul_one]
  refine ⟨step_adj (T.step_translatedTypeKernel ν), W, m, h1, fun x hx => fx x (hm hx), ?_⟩
  simp only [(s_haar (E := ℚ)).int, adj, conj_conj]
  have e (y) : (fun x => tk J χ x * W (y * x)) = (J : Set (AdicGeneralLinear v n)).indicator fun _ => W y := funext fun x => by
    by_cases c : x ∈ J
    · rw [Set.indicator_of_mem c, tk, ite_eq_left c, h2 x c, mul_left_comm, T.cj c, mul_one]
    · rw [Set.indicator_of_notMem c, tk, ite_eq_right c, zero_mul]
  rw [integral_inv_eq_self (fun x => nk J χ ν x * W x), T.integral_translatedTypeKernel_mul ν (lc_of T.nhds fx).continuous]
  simp only [e, integral_indicator_const _ T.isOpen.measurableSet, real_smul, mul_left_comm _ (((muAt n v).real (J : Set (AdicGeneralLinear v n)) : ℝ) : ℂ), ← Finset.mul_sum]
  refine mul_ne_zero (ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨(T.isOpen.measure_pos _ ⟨1, J.one_mem⟩).ne', T.cpt.measure_lt_top.ne⟩)) ?_
  simpa only [act, Finsupp.sum, one_mul] using h W h1 h2 (by rw [h3 1 J.one_mem, T.one]) h4
theorem generic_typeKernel (L : St_local) : Generic (tk J χ) := by
  have := T.generic L (Finsupp.single 1 1) fun W _ _ h _ => by simp [act, h]
  have e : nk J χ (Finsupp.single 1 1) = tk J χ := funext fun x => by simp [nk]
  rwa [e, T.adjoint_typeKernel] at this
end IsCompactOpenType

theorem scalarUnitMatrix_val {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
theorem scalarMatrix_mul₆ {R : Type} [CommRing R] (a b : Rˣ) : (blockScalarDiagonal n (a * b) : GL (Fin n) R) = blockScalarDiagonal n a * blockScalarDiagonal n b := by
  ext1; simp [scalarUnitMatrix_val, smul_smul, mul_comm]
theorem scalarUnitMatrix_commute {R : Type} [CommRing R] (z : Rˣ) (g : GL (Fin n) R) : Commute (blockScalarDiagonal n z) g := Units.ext (by simp [scalarUnitMatrix_val])
theorem continuous_scalarMatrix₄ : Continuous (blockScalarDiagonal n : (Ad ℚ)ˣ → G ℚ n) := Units.continuous_iff.2 ⟨by simp only [Function.comp_def, scalarUnitMatrix_val]; fun_prop, by
  have : ∀ z : (Ad ℚ)ˣ, (blockScalarDiagonal n z : G ℚ n)⁻¹.val = (z⁻¹).val • 1 := fun z => scalarUnitMatrix_val z⁻¹
  simp only [this]; exact Units.continuous_coe_inv.smul continuous_const⟩
theorem logNormDet_map_mul₃ (a b : G ℚ n) : lnd (a * b) = lnd a + lnd b := Proofs₂.PairingElementarySymmetricAdjoint.logDet_map_mul (adelic_analysis_logarithm_statement ℚ) a b
theorem logNormDet_realScalar (x : ℝ) : lnd (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = n * x := by
  have hl := adelic_analysis_logarithm_statement ℚ
  have e : GeneralLinearGroup.det (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = zr ℚ x ^ n := Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, scalarUnitMatrix_val]; simp)
  have p (a : (Ad ℚ)ˣ) (j : ℕ) : ln (a ^ j) = j * ln a := by
    induction j with
    | zero => have := hl.mul 1 1; simp only [mul_one] at this; simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
    | succ j ih => rw [pow_succ, hl.mul, ih]; push_cast; ring
  rw [lnd, e, p, (hl.zr x).1]

theorem Fa_slice_of_Au (hn : 1 ≤ n) (t : ℝ) {f : Fn n} (h : Au f) : Fa (slice t f) := by
  have hl := adelic_analysis_logarithm_statement ℚ
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨⟨⟨h.cont.comp ((continuous_scalarMatrix₄.comp (hl.zr'.1.comp ((continuous_const.sub (Proofs₂.PairingElementarySymmetricAdjoint.continuous_logDet_of_ideleLogNorm hl)).div_const _))).mul continuous_id),
    C, fun g => hC _⟩, fun γ g e => ?_⟩, fun x g => ?_⟩
  · rw [slice, slice, logNormDet_map_mul₃, Proofs₂.PairingElementarySymmetricAdjoint.logDet_rational_eq_zero hl, zero_add, ← mul_assoc, (scalarUnitMatrix_commute _ _).eq, mul_assoc, h.inv γ _ e]
  · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [slice, slice, logNormDet_map_mul₃, logNormDet_realScalar, ← mul_assoc, ← scalarMatrix_mul₆, ← hl.zr'.2, show (t - (n * x + lnd g)) / n + x = (t - lnd g) / n by field_simp; ring]
theorem slice_convolutionAt (t : ℝ) {κ : AdicGeneralLinear v n → ℂ} (h : ∀ x, κ x ≠ 0 → ‖x.val.det‖ = 1) (f : Fn n) : slice t (convolutionAt v κ f) = convolutionAt v κ (slice t f) := funext fun g => by
  simp only [slice, convolutionAt]
  refine congrArg intAt (funext fun x => ?_)
  by_cases c : κ x = 0
  · simp [c]
  · rw [logNormDet_map_mul₃, Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed_eq_zero (adelicAnalysis_aux_three_holds ℚ n) (adelic_analysis_logarithm_statement ℚ) v x (h x c), add_zero, mul_assoc]
theorem keep (H : HilbertSpaceProperties n) {κ : AdicGeneralLinear v n → ℂ} (h : Step κ) (f : Fn n) : (Au f → Au (convolutionAt v κ f)) ∧ (Fa f → Fa (convolutionAt v κ f)) :=
  have := (H.op _ _ _ (H.opAt v κ (by simpa using step_int h (continuous_const (y := 1))))).keep f
  ⟨this.2.1, this.2.2.1⟩
theorem ip_slice_op_eq_zero (hn : 1 ≤ n) (H : HilbertSpaceProperties n) (P : Probe n) (d₀ : ∀ x, P.k₀ x ≠ 0 → ‖x.val.det‖ = 1) (d₁ : ∀ x, P.k₁ x ≠ 0 → ‖x.val.det‖ = 1) (t : ℝ) {f φ : Fn n}
    (hf : Au f) (hφ : Fa φ) (z : convolutionAt P.v₁ (adj P.k₁) (convolutionAt P.v₀ (adj P.k₀) φ) = 0) : ip (slice t (P.op f)) φ = 0 := by
  have F := Fa_slice_of_Au hn t hf
  rw [Probe.op, slice_convolutionAt t d₀, slice_convolutionAt t d₁, H.adjAt _ _ _ _ P.g₀.1 ((keep H P.g₁.1 _).2 F) hφ]
  refine (H.adjAt _ _ _ _ P.g₁.1 F ((keep H (step_adj P.g₀.1) _).2 hφ)).trans ((congrArg _ z).trans ?_)
  simp [ip]
theorem comm_jFin {w : Pl ℚ} (h : v ≠ w) (x : AdicGeneralLinear v n) (y : AdicGeneralLinear w n) : Commute (finitePlaceEmbedding v x : G ℚ n) (finitePlaceEmbedding w y) := by
  have C := adelicAnalysis_aux_three_holds ℚ n
  refine C.ext _ _ (by simp [(C.jF v x).1, (C.jF w y).1]) fun u => ?_
  by_cases e : u = v
  · subst e; simp [(C.jF w y).2.2 u h]
  · simp [(C.jF v x).2.2 u e]
theorem convolutionAt_eigen_other_place {w : Pl ℚ} (h : v ≠ w) (κ : AdicGeneralLinear w n → ℂ) {f : Fn n} {x : AdicGeneralLinear v n} {c : ℂ} (e : ∀ g, f (g * finitePlaceEmbedding v x) = c * f g) (g) :
    convolutionAt w κ f (g * finitePlaceEmbedding v x) = c * convolutionAt w κ f g := by
  simp only [convolutionAt, (s_haar (E := ℚ)).int]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only []
  rw [mul_assoc, (comm_jFin h x y).eq, ← mul_assoc, e, mul_left_comm]

end WhittakerRestrictionsSpan
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
