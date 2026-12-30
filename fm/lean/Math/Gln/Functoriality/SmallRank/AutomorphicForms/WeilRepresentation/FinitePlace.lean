import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
theorem vadd_le {x y : Fin n → Fv F v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem schwartzBruhat_exists_period (Φ : SchwartzBruhatSpace n v) : ∃ η : ℝ, 0 < η ∧ ∀ x t, ‖t‖ ≤ η → Φ.1 (x + t) = Φ.1 x := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := tsupport Φ.1)
    (c := fun c : ℂ => Φ.1 ⁻¹' {c}) Φ.2.2 (fun c => Φ.2.1 _) (fun x _ => by simp)
  have key : ∀ x t, ‖t‖ ≤ δ / 2 → Φ.1 x ≠ 0 → Φ.1 (x + t) = Φ.1 x := fun x t ht hx => by
    obtain ⟨c, hc⟩ := h x (subset_tsupport _ hx)
    have h1 : Φ.1 x = c := hc (Metric.mem_ball_self hδ)
    have h2 : Φ.1 (x + t) = c := hc (by simp; linarith)
    rw [h1, h2]
  refine ⟨δ / 2, by positivity, fun x t ht => ?_⟩
  by_cases hx : Φ.1 x = 0
  · by_contra e
    have := key (x + t) (-t) (by rwa [norm_neg]) (by rwa [← hx])
    exact e (by simpa using this.symm)
  · exact key x t ht hx
theorem schwartzBruhat_integrable (Φ : SchwartzBruhatSpace n v) : Integrable Φ.1 (integralVectorHaar n v) :=
  Φ.2.1.continuous.integrable_of_hasCompactSupport Φ.2.2
theorem char_lc (hc : Continuous χ) : IsLocallyConstant fun x => (χ x : ℂ) := by
  obtain ⟨η, hη, h⟩ := char_triv χ hc
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x hη] with y hy
  have : y = x + (y - x) := by ring
  rw [this, χ.map_add_eq_mul, h (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
def twS (hc : Continuous χ) (q : (Fin n → Fv F v) → Fv F v) (hq : Continuous q) (r : Fin n → Fv F v)
    {N : Fv F v} (hN : N ≠ 0) (Φ : SchwartzBruhatSpace n v) : SchwartzBruhatSpace n v :=
  ⟨fun z => Φ.1 (r + N • z) * χ (q z),
    (Φ.2.1.comp_continuous (by fun_prop)).mul ((char_lc hc).comp_continuous hq),
    (Φ.2.2.comp_homeomorph ((Homeomorph.smulOfNeZero N hN).trans (Homeomorph.addLeft r))).mul_right⟩
theorem heisenberg_mem_schwartzBruhat (hc : Continuous χ) (a : Fin n ⊕ Fin n → Fv F v) (Φ : SchwartzBruhatSpace n v) :
    localHeisenbergAction χ a Φ.1 ∈ SchwartzBruhatSpace n v := by
  have := (twS hc (fun x => x ⬝ᵥ (a ∘ Sum.inr) + (a ∘ Sum.inl) ⬝ᵥ (a ∘ Sum.inr) / 2)
    (((continuous_id.dotProduct continuous_const)).add continuous_const) (a ∘ Sum.inl) one_ne_zero Φ).2
  refine (congrArg (· ∈ SchwartzBruhatSpace n v) (funext fun x => ?_)).mp this
  change Φ.1 (_ + (1 : Fv F v) • x) * _ = _
  rw [localHeisenbergAction, one_smul, mul_comm, add_comm _ x]
theorem int_affine (f : (Fin n → Fv F v) → ℂ) (r : Fin n → Fv F v) {N : Fv F v} (hN : N ≠ 0) :
    ∫ x, f x ∂integralVectorHaar n v = ((‖N‖ ^ n : ℝ) : ℂ) * ∫ z, f (r + N • z) ∂integralVectorHaar n v := by
  obtain ⟨k, hk⟩ := exists_norm_zpow hN
  have h : (integralVectorHaar n v).map (Homeomorph.smulOfNeZero N hN) = ENNReal.ofReal (‖N‖ ^ n)⁻¹ • integralVectorHaar n v := by
    refine map_eq_of_set _ (DistribMulAction.toAddEquiv (Fin n → Fv F v) (Units.mk0 N hN))
      (continuous_const_smul N) (continuous_const_smul (Units.mk0 N hN)⁻¹) (meas_ball 1) (by simp [vectorVolume_unitBall])
      (by simp [vectorVolume_unitBall]) ?_
    rw [vectorVolume_unitBall, mul_one, hk, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg, mul_comm, ← mul_neg,
      ← vectorVolume_ball]
    congr 1; ext x
    change ‖N • x‖ ≤ 1 ↔ ‖x‖ ≤ _
    rw [norm_smul, hk, _root_.zpow_neg, ← one_div, le_div_iff₀' (zpow_pos (residueCard_pos₃ v) k)]
  have h := integral_of_map _ (by positivity) h fun x => f (r + x)
  simp only [Homeomorph.smulOfNeZero_apply] at h
  rw [h, integral_add_left_eq_self (μ := integralVectorHaar n v) f r, ← mul_assoc, ← Complex.ofReal_mul]
  simp [hN]
theorem integral_indicator_integers : ∫ x, integralVectorIndicator n v x ∂integralVectorHaar n v = 1 := by
  have : integralVectorIndicator n v = {x : Fin n → Fv F v | ‖x‖ ≤ 1}.indicator fun _ => (1 : ℂ) := by
    funext x; simp [integralVectorIndicator, Set.indicator_apply]
  rw [this, integral_indicator_const _ (meas_ball 1)]
  simp [Measure.real, vectorVolume_unitBall]
def cosetIndicator₃ (r : Fin n → Fv F v) {N : Fv F v} (hN : N ≠ 0) : SchwartzBruhatSpace n v :=
  twS (χ := 1) continuous_const 0 continuous_const (-N⁻¹ • r) (inv_ne_zero hN) (integralIndicatorSchwartz n v)
open Classical in
theorem cosetIndicator_apply (r : Fin n → Fv F v) {N : Fv F v} (hN : N ≠ 0) (x : Fin n → Fv F v) :
    (cosetIndicator₃ r hN).1 x = if ∀ i, ‖(x i - r i) / N‖ ≤ 1 then 1 else 0 := by
  have : ∀ i, (-N⁻¹ • r + N⁻¹ • x) i = (x i - r i) / N := fun i => by simp; ring
  simp only [cosetIndicator₃, twS, integralIndicatorSchwartz, integralVectorIndicator, AddChar.one_apply, Circle.coe_one, mul_one,
    pi_norm_le_iff_of_nonneg zero_le_one, this]
theorem exists_ann (h : χ ≠ 1) : ∃ B : ℝ, (Unram v χ → B ≤ 1) ∧
    ∀ x, (∀ z, ‖z‖ ≤ 1 → χ (x * z) = 1) → ‖x‖ ≤ B := by
  have key : ∀ y x, χ y ≠ 1 → (∀ z, ‖z‖ ≤ 1 → χ (x * z) = 1) → ‖x‖ < ‖y‖ := fun y x hy hx => by
    by_contra! e
    have y0 : y ≠ 0 := by rintro rfl; simp at hy
    have x0 : x ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 y0).trans_le e)
    exact hy (by
      simpa [mul_div_cancel₀ _ x0] using hx (y / x) (by
        rw [norm_div]; exact div_le_one_of_le₀ e (norm_nonneg _)))
  by_cases hu : Unram v χ
  · obtain ⟨y, hy, hy'⟩ := hu.2
    exact ⟨1, fun _ => le_rfl, fun x hx => by
      by_contra! e
      exact absurd (((one_lt_norm_iff x).1 e).trans_lt (key y x hy' hx)) (not_lt.2 hy)⟩
  · obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
      by_contra! e; exact h (AddChar.ext _ _ e)
    exact ⟨‖y‖, fun h => absurd h hu, fun x hx => (key y x hy hx).le⟩
variable (M : Mp n v χ)
theorem eq_s (h : OddUnram v χ) {x : M.G} (hx : M.pr x ∈ Kv n v)
    (h1 : (M.ω x (integralIndicatorSchwartz n v)).1 0 = 1) : ∃ k, x = M.s k := by
  obtain ⟨hK, -, -, hs⟩ := M.good h
  have hx' : M.pr x ∈ M.K' := by rw [hK]; exact hx
  refine ⟨⟨M.pr x, hx'⟩, (M.eq_or_eq_central_mul_of_proj_eq (M.projSection ⟨_, hx'⟩).symm).resolve_right fun e => ?_⟩
  rw [e, map_mul, Module.End.mul_apply, hs _ _ rfl, M.weilRep_central_eq_neg] at h1
  simp [integralIndicatorSchwartz, integralVectorIndicator] at h1
  norm_num at h1
theorem exists_eq_of_mem_integralGL_of_oddUnramified (h : OddUnram v χ) {a} (ha : a ∈ IntegralGLSubgroup v (Fin n)) : ∃ k, M.mt a = M.s k :=
  eq_s M h (by rw [M.proj_auxMap_eq]; exact siegelLevi_mem_Kv_iff.2 ha) (by
    rw [M.ω_m, (M.good h).2.2.1 _ (norm_det_integralGLSubgroup ha), norm_det_integralGLSubgroup ha]; simp [integralIndicatorSchwartz, integralVectorIndicator])
theorem exists_nt_eq_s_of_intM (h : OddUnram v χ) {b : Sym n _} (hb : IsIntegralMatrix₃ v b.1) : ∃ k, M.nt b = M.s k :=
  eq_s M h (by rw [M.proj_unipotentLift]; exact siegelUnipotent_mem_Kv_iff.2 hb) (by rw [M.ω_n]; simp [integralIndicatorSchwartz, integralVectorIndicator])
theorem wt_s (h : OddUnram v χ) : ∃ k, M.wt = M.s k :=
  eq_s M h (by rw [M.proj_weylLift]; exact weylElement_mem_integralSp) (by
    rw [M.ω_w, (M.good h).2.1]; simpa [integralIndicatorSchwartz] using integral_indicator_integers)
end SymplecticTransfer.GlobalWeilRepresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F}
  {χ : AddChar (Fv F v) Circle}
abbrev Ov (v : Pl F) : Subring (Fv F v) := (v.adicCompletionIntegers F).toSubring
theorem mem_integers_iff_norm_le_one₂₀ {x : Fv F v} : x ∈ Ov v ↔ ‖x‖ ≤ 1 := mem_int_iff x
theorem mem_coset {r x : Fin n → Fv F v} {N : Fv F v} (hN : N ≠ 0) :
    x ∈ CellEstimates.cosetO (Ov v) r N ↔ ∀ i, ‖(x i - r i) / N‖ ≤ 1 :=
  forall_congr' fun i => ⟨fun ⟨z, hz, e⟩ => by
    rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hN]; exact mem_integers_iff_norm_le_one₂₀.1 hz,
    fun h => ⟨_, mem_integers_iff_norm_le_one₂₀.2 h, by field_simp; ring⟩⟩
theorem coset_meas (r : Fin n → Fv F v) (N : Fv F v) : MeasurableSet (CellEstimates.cosetO (Ov v) r N) := by
  have : CellEstimates.cosetO (Ov v) r N = ⋂ i, (fun x => x i) ⁻¹' ((fun z => r i + N * z) '' {z | ‖z‖ ≤ 1}) := by
    ext x; simp [CellEstimates.cosetO, mem_int_iff, eq_comm]
  rw [this]
  exact (isClosed_iInter fun i => (((isCompact_int v).image (by fun_prop)).isClosed).preimage
    (continuous_apply i)).measurableSet
theorem coset_vol {N : Fv F v} (hN : N ≠ 0) :
    integralVectorHaar n v (CellEstimates.cosetO (Ov v) 0 N) = ENNReal.ofReal (‖N‖ ^ n) := by
  obtain ⟨k, hk⟩ := exists_norm_zpow hN
  rw [hk, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, ← vectorVolume_ball, vec_ball_eq (zpow_pos (residueCard_pos₃ v) _).le]
  congr 1; ext x
  simp [mem_coset hN, hk, div_le_one (zpow_pos (residueCard_pos₃ v) k)]
theorem cosetIndicator_eq (r : Fin n → Fv F v) {N : Fv F v} (hN : N ≠ 0) :
    (cosetIndicator₃ r hN).1 = CellEstimates.cosetIndicator₄ (Ov v) r N := by
  funext x
  rw [cosetIndicator_apply, CellEstimates.cosetIndicator₄]
  split_ifs with h
  · rw [Set.indicator_of_mem ((mem_coset hN).2 h)]; rfl
  · rw [Set.indicator_of_notMem fun e => h ((mem_coset hN).1 e)]
theorem weil_cosetIndicator_support_and_norm_le (M : Mp n v χ) (hc : Continuous χ) (h1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (hH : ∀ x (Φ Φ' : SchwartzBruhatSpace n v) a, Φ'.1 = localHeisenbergAction χ a Φ.1 →
      (M.ω x Φ').1 = localHeisenbergAction χ (a ᵥ* ((M.pr x)⁻¹).val) (M.ω x Φ).1)
    {k : M.G} (hk : M.pr k ∈ Kv n v) (r : Fin n → Fv F v) {N t : Fv F v} (hN : N ≠ 0) (ht : t ≠ 0)
    (hN1 : ‖N‖ ≤ 1) (ht1 : ‖t‖ ≤ 1) (hr : ∀ i, ‖N * t * r i‖ ≤ 1) (x : Fin n → Fv F v) :
    ((M.ω k (cosetIndicator₃ r hN)).1 x ≠ 0 → ∀ i z, ‖z‖ ≤ 1 → χ (2 * (N * t) * x i * z) = 1) ∧
    ‖(M.ω k (cosetIndicator₃ r hN)).1 x‖ ≤ ‖2 * t‖⁻¹ ^ (n / 2 : ℝ) := by
  classical
  letI : Invertible (2 : Fv F v) := invertibleOfNonzero two_ne_zero
  have eh : ∀ a (Φ : (Fin n → Fv F v) → ℂ), CellEstimates.heis χ a Φ = localHeisenbergAction χ a Φ := fun a Φ => by
    funext x
    rw [CellEstimates.heis, localHeisenbergAction, invOf_eq_inv, inv_mul_eq_div]; rfl
  let U : ((Fin n → Fv F v) → ℂ) → (Fin n → Fv F v) → ℂ := fun f =>
    if h : f ∈ SchwartzBruhatSpace n v then (M.ω k ⟨f, h⟩).1 else 0
  have hU : ∀ Φ : SchwartzBruhatSpace n v, U Φ.1 = (M.ω k Φ).1 := fun Φ => dif_pos Φ.2
  obtain ⟨a, -, b⟩ := CellEstimates.lemma43abs (Fv F v) n (integralVectorHaar n v) (Ov v) χ (SchwartzBruhatSpace n v) U (M.pr k).val
    ((M.pr k)⁻¹).val (fun z hz => h1 z (mem_integers_iff_norm_le_one₂₀.1 hz)) coset_meas
    (fun i j => mem_integers_iff_norm_le_one₂₀.2 (mem_integralSp_iff.1 hk i j)) (congrArg Subtype.val (mul_inv_cancel (M.pr k)))
    (fun Φ hΦ a => by
      rw [eh, eh, hU ⟨Φ, hΦ⟩, hU ⟨_, heisenberg_mem_schwartzBruhat hc a ⟨Φ, hΦ⟩⟩]; exact hH _ _ _ _ rfl)
    (fun Φ hΦ => by rw [hU ⟨Φ, hΦ⟩]; exact M.ω_unit k ⟨Φ, hΦ⟩) r N t (mem_integers_iff_norm_le_one₂₀.2 hN1) (mem_integers_iff_norm_le_one₂₀.2 ht1)
    (fun i => mem_integers_iff_norm_le_one₂₀.2 (hr i)) (by rw [← cosetIndicator_eq r hN]; exact (cosetIndicator₃ r hN).2) x
  rw [← cosetIndicator_eq r hN, hU] at a b
  refine ⟨fun h i z hz => a h i z (mem_integers_iff_norm_le_one₂₀.2 hz), ?_⟩
  have h2 : 0 < ‖2 * t‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero ht)
  have h3 : 0 < ‖N‖ := norm_pos_iff.2 hN
  rw [coset_vol hN, coset_vol (mul_ne_zero two_ne_zero (mul_ne_zero hN ht)), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), mul_left_comm, norm_mul N, mul_pow, mul_left_comm,
    mul_le_iff_le_one_right (by positivity), ← le_div_iff₀ (by positivity), one_div, ← inv_pow] at b
  rw [show (n : ℝ) / 2 = n * (1 / 2) by ring, Real.rpow_mul (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le b
theorem weil_cosetIndicator_iwasawa_support_and_norm_le (M : Mp n v χ) (hc : Continuous χ) (h1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (hH : ∀ x (Φ Φ' : SchwartzBruhatSpace n v) a, Φ'.1 = localHeisenbergAction χ a Φ.1 →
      (M.ω x Φ').1 = localHeisenbergAction χ (a ᵥ* ((M.pr x)⁻¹).val) (M.ω x Φ).1)
    {g : M.G} {b c k} (hk : k ∈ Kv n v) (hg : M.pr g = nS b * mS c * k) (r : Fin n → Fv F v)
    {N t : Fv F v} (hN : N ≠ 0) (ht : t ≠ 0)
    (hN1 : ‖N‖ ≤ 1) (ht1 : ‖t‖ ≤ 1) (hr : ∀ i, ‖N * t * r i‖ ≤ 1) (y : Fin n → Fv F v)
    {B : ℝ} (hB : ∀ x, (∀ z, ‖z‖ ≤ 1 → χ (x * z) = 1) → ‖x‖ ≤ B) :
    ((M.ω g (cosetIndicator₃ r hN)).1 y ≠ 0 → ∀ i,
      ‖N * t * y i‖ ≤ ‖(2 : Fv F v)‖⁻¹ * B * matrixEntrySupNorm (c⁻¹).val) ∧
    ‖(M.ω g (cosetIndicator₃ r hN)).1 y‖ ≤ ‖c.val.det‖ ^ (1 / 2 : ℝ) * ‖2 * t‖⁻¹ ^ (n / 2 : ℝ) := by
  obtain ⟨h2, h3⟩ := weil_cosetIndicator_support_and_norm_le M hc h1 hH (k := (M.nt b * M.mt c)⁻¹ * g)
    (by rw [map_mul, map_inv, map_mul, M.proj_unipotentLift, M.proj_auxMap_eq, hg, inv_mul_cancel_left]; exact hk)
    r hN ht hN1 ht1 hr (y ᵥ* c.val)
  have e : ‖(M.ω g (cosetIndicator₃ r hN)).1 y‖ = ‖c.val.det‖ ^ (1 / 2 : ℝ) *
      ‖(M.ω ((M.nt b * M.mt c)⁻¹ * g) (cosetIndicator₃ r hN)).1 (y ᵥ* c.val)‖ := by
    conv_lhs => rw [← mul_inv_cancel_left (M.nt b * M.mt c) g, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, M.ω_n, M.ω_m]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, M.γψ_norm _ c.det_ne_zero, Circle.norm_coe,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  refine ⟨fun h i => ?_, by rw [e]; gcongr⟩
  have h4 := fun j => hB _ (h2 (fun h0 => h (norm_eq_zero.1 (by rw [e, h0]; simp))) j)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (h4 i)
  have e2 : N * t * y i = ∑ j, 2⁻¹ * (2 * (N * t) * (y ᵥ* c.val) j) * (c⁻¹).val j i := by
    have : y i = ∑ j, (y ᵥ* c.val) j * (c⁻¹).val j i := by
      change _ = ((y ᵥ* c.val) ᵥ* (c⁻¹).val) i
      rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [e2]
  refine norm_sum_le_of_le_local _ _ (by unfold matrixEntrySupNorm; positivity) fun j _ => ?_
  rw [norm_mul, norm_mul, norm_inv]
  have : ‖(c⁻¹).val j i‖ ≤ matrixEntrySupNorm (c⁻¹).val :=
    (norm_le_pi_norm (fun i => (c⁻¹).val j i) i).trans
      (norm_le_pi_norm (fun j i => (c⁻¹).val j i) j)
  have := h4 j
  gcongr
end SymplecticTransfer.GlobalWeilRepresentation
end
end
