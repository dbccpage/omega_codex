import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LaurentSeriesUniqueness

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n m : ℕ} {A B : GLv v m → ℂ} {a b : GLv v m → ℝ} {s : ℂ} {σ : ℝ} {t : kv v}
namespace Zeta
set_option linter.unusedSectionVars false

theorem continuous_of_smooth_mod_unipotent (h : SmN v A) : Continuous A := let ⟨_, t0, ht⟩ := h.2; (isLocallyConstant_of_smoothOfLevel t0 ht).continuous
theorem continuous_power (n : ℕ) (h : Continuous A) (s : ℂ) : Continuous (power n A s) := h.mul (((continuous_ofReal.comp (Units.continuous_val.matrix_det.norm.log fun g =>
  norm_ne_zero_iff.2 (GeneralLinearGroup.det g).ne_zero)).const_mul _).cexp)
theorem norm_power (n : ℕ) (A : GLv v m → ℂ) (s : ℂ) (g) : ‖power n A s g‖ = ‖A g‖ * Real.exp ((s.re - (n - m) / 2) * Real.log ‖g.val.det‖) := by
  rw [power, norm_mul, norm_exp, re_mul_ofReal]; simp
theorem power_real (n : ℕ) (a : GLv v m → ℝ) (σ : ℝ) : power n (fun g => a g) σ = fun g => ((a g * Real.exp ((σ - (n - m) / 2) * Real.log ‖g.val.det‖) : ℝ) : ℂ) := funext fun g => by simp [power]
theorem summable (h : Converges L.μ L.ϖ n A) (hs : 0 < s.re) : Summable fun l => ‖cell L.μ L.ϖ (power n A s) l‖ := (h s hs).norm.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cell_le L _)
theorem converges_of_le (hB : Continuous B) (h : Converges L.μ L.ϖ n B) (le : ∀ g, ‖A g‖ ≤ ‖B g‖) : Converges L.μ L.ϖ n A := fun s hs => (h s hs).norm.of_norm_bounded
  (cell_mono L (continuous_power n hB s).norm fun g => by rw [norm_real, norm_norm, norm_power, norm_power]; gcongr; exact le g)
theorem converges_congr (h : Converges L.μ L.ϖ n B) (e : ∀ g, ‖A g‖ = ‖B g‖) : Converges L.μ L.ϖ n A := fun s hs => by simpa only [norm_power, e] using h s hs
theorem converges_smul (z : ℂ) (h : Converges L.μ L.ϖ n A) : Converges L.μ L.ϖ n fun g => z * A g := fun s hs => by
  simpa only [norm_power, norm_mul, ← cell_smul, mul_assoc, ofReal_mul] using (h s hs).mul_left (‖z‖ : ℂ)
theorem converges_add (hA : Continuous A) (hB : Continuous B) (h : Converges L.μ L.ϖ n A) (h' : Converges L.μ L.ϖ n B) : Converges L.μ L.ϖ n (A + B) := fun s hs => by
  have c := (continuous_power n hA s).norm
  have c' := (continuous_power n hB s).norm
  refine ((h s hs).add (h' s hs)).norm.of_norm_bounded fun l => ?_
  rw [← cell_add L (continuous_ofReal.comp' c) (continuous_ofReal.comp' c')]
  refine (cell_mono L (c.add c') (fun g => ?_) l).trans_eq (by congr 2; funext g; simp)
  rw [norm_real, norm_norm, power, Pi.add_apply, add_mul]; exact norm_add_le _ _
theorem smul (z : ℂ) (A : GLv v m → ℂ) (s : ℂ) : zeta L.μ L.ϖ n (fun g => z * A g) s = z * zeta L.μ L.ϖ n A s := by
  simp only [zeta, ← tsum_mul_left, ← cell_smul]; congr; funext l; congr; funext g; simp only [power, mul_assoc]
theorem add (hA : Continuous A) (hB : Continuous B) (h : Converges L.μ L.ϖ n A) (h' : Converges L.μ L.ϖ n B) (hs : 0 < s.re) :
    zeta L.μ L.ϖ n (A + B) s = zeta L.μ L.ϖ n A s + zeta L.μ L.ϖ n B s := by
  have : power n (A + B) s = power n A s + power n B s := funext fun g => add_mul _ _ _
  simp only [zeta, this, cell_add L (continuous_power n hA s) (continuous_power n hB s)]
  exact (summable h hs).of_norm.tsum_add (summable h' hs).of_norm
theorem star_eq (A : GLv v m → ℂ) (s : ℂ) : zeta L.μ L.ϖ n (star A) s = conj (zeta L.μ L.ϖ n A (conj s)) := by
  simp only [zeta, conj_tsum, ← cell_conj]; congr; funext l; congr; funext g
  simp [power, ← exp_conj, map_ofNat]
theorem norm_eq (h : ∀ g, 0 ≤ a g) (σ : ℝ) : ‖zeta L.μ L.ϖ n (fun g => a g) σ‖ = ∑' l, ‖cell L.μ L.ϖ (power n (fun g => a g) σ) l‖ := by
  rw [zeta, power_real, tsum_congr (cell_nonneg L fun g => mul_nonneg (h g) (Real.exp_nonneg _)), ← ofReal_tsum, norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
theorem nonneg (h : ∀ g, 0 ≤ a g) (σ : ℝ) : zeta L.μ L.ϖ n (fun g => a g) σ = ‖zeta L.μ L.ϖ n (fun g => a g) σ‖ := by
  rw [norm_eq h, ofReal_tsum, zeta, power_real]; exact tsum_congr (cell_nonneg L fun g => mul_nonneg (h g) (Real.exp_nonneg _))
theorem mono (hb : Continuous b) (h : Converges L.μ L.ϖ n fun g => b g) (le : ∀ g, ‖A g‖ ≤ b g) (hs : 0 < s.re) : ‖zeta L.μ L.ϖ n A s‖ ≤ ‖zeta L.μ L.ϖ n (fun g => b g) s.re‖ := by
  rw [norm_eq fun g => (norm_nonneg _).trans (le g)]
  refine tsum_of_norm_bounded (summable h (s := s.re) hs).hasSum fun l => ?_
  have c := continuous_re.comp' (continuous_power n (continuous_ofReal.comp' hb) s.re)
  rw [power_real] at c ⊢
  exact cell_mono L c (fun g => by rw [norm_power, ofReal_re]; gcongr; exact le g) l
theorem term_le (h0 : ∀ g, 0 ≤ a g) (h : Converges L.μ L.ϖ n fun g => a g) (hσ : 0 < σ) (l : Fin m → ℤ) :
    ‖cell L.μ L.ϖ (fun g => a g) l‖ * q v ^ (-(σ - (n - m) / 2) * ∑ i, (l i : ℝ)) ≤ ‖zeta L.μ L.ϖ n (fun g => a g) σ‖ := by
  rw [norm_eq h0]
  refine le_trans (le_of_eq ?_) ((summable h (s := σ) hσ).le_tsum l fun _ _ => norm_nonneg _)
  rw [cell_power', norm_mul, _root_.norm_zpow, Equation.norm_residueCardCpow, ← Real.rpow_intCast, ← Real.rpow_mul (one_pos.trans one_lt_q).le]
  simp
theorem ne_zero (h0 : ∀ g, 0 ≤ a g) (ha : SmN v fun g => a g) (h : Converges L.μ L.ϖ n fun g => a g) (hσ : 0 < σ) {g} (hg : a g ≠ 0) : zeta L.μ L.ϖ n (fun g => a g) σ ≠ 0 := by
  obtain ⟨l, ⟨u, hu, κ, hκ, rfl⟩, -⟩ := iwasawa L g
  rw [ofReal_injective (ha.1 u _ hu)] at hg
  exact norm_pos_iff.1 (lt_of_lt_of_le (mul_pos (norm_pos_iff.2 (cell_pos L (continuous_re.comp' (continuous_of_smooth_mod_unipotent ha)) h0 hκ hg))
    (Real.rpow_pos_of_pos (one_pos.trans one_lt_q) _)) (term_le h0 h hσ l))
variable (L m) in
theorem value_le_cell (ht : t ≠ 0) : ∃ r > (0 : ℝ), ∀ a : GLv v m → ℝ, (∀ g, 0 ≤ a g) → IsCongruenceRightInvariant v t (fun g => a g) → ∀ l, ∀ o ∈ KO v m,
    r * q v ^ twoRhoPairing l * a (diagPow L.ϖ l * o) ≤ ‖cell L.μ L.ϖ (fun g => a g) l‖ := by
  obtain ⟨_, _, P, _, _, -, _, H⟩ := exists_mean L m
  have op : IsOpen {κ : KO v m | κ.1 ∈ congr v m t} := (isOpen_Kl ht).preimage continuous_subtype_val
  refine ⟨P.real {κ | κ.1 ∈ congr v m t}, ENNReal.toReal_pos (op.measure_ne_zero P ⟨1, (congr v m t).one_mem⟩) (measure_ne_top _ _), fun a h0 ha l o ho => ?_⟩
  have c : Continuous a := continuous_re.comp' (isLocallyConstant_of_smoothOfLevel ht ha).continuous
  rw [H, norm_mul, Cell.norm_q, integral_complex_ofReal, norm_real, mul_right_comm, mul_comm, ← integral_mul_left_eq_self _ (⟨o, ho⟩ : KO v m)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) (zpow_nonneg (one_pos.trans one_lt_q).le _)
  simp only [Subgroup.coe_mul, ← mul_assoc]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := {κ | κ.1 ∈ congr v m t}) (Cell.int P c _) (.of_forall fun _ => h0 _))
  rw [setIntegral_congr_fun op.measurableSet fun κ hκ => ofReal_injective (smoothOfLevel_iff.1 ha _ hκ _), setIntegral_const]; rfl
theorem move (hA : SmN v A) (h : Converges L.μ L.ϖ n A) (y : GLv v m) : SmN v (fun g => A (g * y)) ∧ Converges L.μ L.ϖ n (fun g => A (g * y)) ∧ ∀ s : ℂ, 0 < s.re →
    exp ((s - (n - m) / 2) * Real.log ‖y.val.det‖) * zeta L.μ L.ϖ n (fun g => A (g * y)) s = zeta L.μ L.ϖ n A s := by
  have d : ∀ h : GLv v m, ‖h.val.det‖ ≠ 0 := fun h => norm_ne_zero_iff.2 (GeneralLinearGroup.det h).ne_zero
  have e (s : ℂ) g : power n A s (g * y) = exp ((s - (n - m) / 2) * Real.log ‖y.val.det‖) * power n (fun g => A (g * y)) s g := by
    simp only [power, Units.val_mul, det_mul, norm_mul, Real.log_mul (d g) (d y), ofReal_add, mul_add, exp_add]; ring
  refine ⟨⟨fun u g hu => by simp only [mul_assoc, hA.1 u _ hu], ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, t0, ht⟩ := hA.2
    obtain ⟨t', t1, H⟩ := exists_smoothOfLevel_act (Finsupp.single y 1) t0
    exact ⟨t', t1, by simpa only [IsCongruenceRightInvariant, act_single, one_mul] using H A ht⟩
  · obtain ⟨u, t, t0, ht⟩ := smoothUnipotentInvariant_power n hA s
    have := (s_invariant K v L m (fun g => (‖power n A s g‖ : ℂ)) y ⟨fun x g hx => by simp only [u x g hx], t, t0, fun κ a b g => by simp only [ht κ a b g]⟩ (by simpa using h s hs)).summable
    simp only [e, norm_mul, ofReal_mul, funext (cell_smul L _ _)] at this
    exact (summable_mul_left_iff (by simp)).1 this
  · simp only [zeta, ← (s_invariant K v L m _ y (smoothUnipotentInvariant_power n hA s) (h s hs)).tsum_eq, e, cell_smul, tsum_mul_left]
theorem twoRho_const_eq_zero (j : ℤ) : twoRhoPairing (fun _ : Fin m => j) = 0 := by
  rw [twoRhoPairing, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range fun i => i]
  have := Finset.sum_range_id_mul_two m
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at this
    rw [mul_comm (2 : ℤ), show ((∑ i ∈ Finset.range (m + 1), i : ℕ) * 2 : ℤ) = (m + 1) * m by exact_mod_cast this]; simp
theorem centre (A : GLv v m → ℂ) {z : (kv v)ˣ} {j : ℤ} (hz : ‖z.val‖ = q v ^ (-j)) (s : ℂ) :
    qs v (s - (n - m) / 2) ^ (m * j) * zeta L.μ L.ϖ n (fun g => A (blockScalarDiagonal m z * g)) s = zeta L.μ L.ϖ n A s := by
  rw [zeta, zeta, ← (Equiv.addLeft fun _ : Fin m => j).tsum_eq (cell L.μ L.ϖ (power n A s)), ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [Equiv.coe_addLeft, cell_power', cell_power', cell_left L A (fun _ => z) _ fun _ => hz, twoRho_const_eq_zero, scalarUnit_eq_diagonal_const]
  simp [Finset.sum_add_distrib, zpow_add₀ (Equation.residueCardCpow_ne (v := v) _)]; ring

variable (L) in
def coeff (n : ℕ) (A : GLv v m → ℂ) (k : ℤ) : ℂ := ∑' l : {l : Fin m → ℤ // ∑ i, l i = k}, cell L.μ L.ϖ (power n A 0) l
theorem hasSum (h : Converges L.μ L.ϖ n A) (hs : 0 < s.re) : HasSum (fun k => coeff L n A k * qs v s ^ k) (zeta L.μ L.ϖ n A s) := by
  unfold zeta
  convert (summable h hs).of_norm.hasSum.tsum_fiberwise fun l => ∑ i, l i using 2 with k
  rw [coeff, ← tsum_mul_right]
  exact tsum_congr fun l => by rw [cell_power L n A s, show ∑ i, l.1 i = k from l.2]
theorem series_unique {c c' : ℤ → ℂ} (σ : ℝ) (h : ∀ s : ℂ, s.re = σ → ∃ z, HasSum (fun k => c k * qs v s ^ k) z ∧ HasSum (fun k => c' k * qs v s ^ k) z) : c = c' := Deligne.SeriesExpansions.unique σ h
theorem eq_zero_of_coeff (h0 : ∀ g, 0 ≤ a g) (ha : SmN v fun g => a g) (h : Converges L.μ L.ϖ n fun g => a g) {k : ℤ} (hk : coeff L n (fun g => a g) k = 0) {g : GLv v m}
    (hg : ‖g.val.det‖ = q v ^ (-k)) : a g = 0 := by
  obtain ⟨l, ⟨u, hu, κ, hκ, rfl⟩, -⟩ := iwasawa L g
  rw [Units.val_mul, det_mul, uni_det hu, one_mul, norm_det_cell L hκ, zpow_right_inj₀ (one_pos.trans one_lt_q) one_lt_q.ne', neg_inj] at hg
  rw [ofReal_injective (ha.1 u _ hu)]
  by_contra h1
  have S : Summable fun l : {l : Fin m → ℤ // ∑ i, l i = k} => ‖cell L.μ L.ϖ (power n (fun g => a g) 0) l‖ := by
    refine (summable_mul_right_iff (norm_ne_zero_iff.2 (zpow_ne_zero k (Equation.residueCardCpow_ne (v := v) 1)))).1 (((summable h (s := 1) one_pos).subtype _).congr fun l => ?_)
    rw [Function.comp, cell_power, norm_mul, show ∑ i, l.1 i = k from l.2]
  rw [coeff, ← ofReal_zero, power_real, tsum_congr fun l => cell_nonneg L (fun g => mul_nonneg (h0 g) (Real.exp_nonneg _)) _, ← ofReal_tsum, ← power_real, ofReal_inj] at hk
  refine (S.tsum_pos (fun _ => norm_nonneg _) ⟨l, hg⟩ (norm_pos_iff.2 ?_)).ne' hk
  rw [cell_power']
  exact mul_ne_zero (cell_pos L (continuous_re.comp' (continuous_of_smooth_mod_unipotent ha)) h0 hκ h1) (zpow_ne_zero _ (Equation.residueCardCpow_ne _))
variable (L) in
def Below (C : ℕ) (A : GLv v m → ℂ) : Prop := ∀ l : Fin m → ℤ, ∀ o ∈ KO v m, A (diagPow L.ϖ l * o) ≠ 0 → ∀ i, -(C : ℤ) ≤ l i
theorem integral_finite {X Q : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Q] [DiscreteTopology Q] [Fintype Q] (P : Measure X) [IsFiniteMeasure P]
    {j : X → Q} (hj : Continuous j) : ∃ c : Q → ℂ, ∀ f : Q → ℂ, ∫ x, f (j x) ∂P = ∑ y, c y * f y := by
  borelize Q
  exact ⟨fun y => (P.map j).real {y}, fun f => (integral_map hj.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm.trans (integral_fintype .of_finite)⟩
variable (L m) in
theorem cell_act (ht : t ≠ 0) : ∃ ν : GLv v m →₀ ℂ, (∀ y ∈ ν.support, y ∈ KO v m) ∧ ∀ A, IsCongruenceRightInvariant v t A → ∀ l, cell L.μ L.ϖ A l = (q v : ℂ) ^ twoRhoPairing l * act ν A (diagPow L.ϖ l) := by
  obtain ⟨_, _, P, _, -, -, -, H⟩ := exists_mean L m
  set U := (congr v m t).subgroupOf (KO v m)
  have := finite_index ht (KO v m) le_rfl
  have := Fintype.ofFinite (KO v m ⧸ U)
  have : DiscreteTopology (KO v m ⧸ U) := QuotientGroup.discreteTopology ((isOpen_Kl ht).preimage continuous_subtype_val)
  obtain ⟨c, hc⟩ := integral_finite P (QuotientGroup.continuous_mk (N := U))
  refine ⟨(Finsupp.equivFunOnFinite.symm c).mapDomain fun c => c.out.1, fun y hy => ?_, fun A hA l => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact c.out.2
  rw [H, act_mapDomain, Finsupp.sum_fintype _ _ (by simp)]
  refine congrArg _ (Eq.trans (congrArg _ (funext fun κ => ?_)) (hc fun c => A (diagPow L.ϖ l * c.out.1)))
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U κ
  rw [hk, Subgroup.coe_mul, ← mul_assoc]; exact (smoothOfLevel_iff.1 hA _ k.2 _).symm
variable (L n m) in
theorem coeff_act (ht : t ≠ 0) (C : ℕ) : ∃ ν : ℤ → GLv v m →₀ ℂ, (∀ k < -(m * C : ℤ), ν k = 0) ∧ ∀ A, IsCongruenceRightInvariant v t A → Below L C A → ∀ k, coeff L n A k = (ν k).sum fun y c => c * A y := by
  obtain ⟨ν, hν, H⟩ := cell_act L m ht
  have fin (k : ℤ) : {l : Fin m → ℤ | ∑ i, l i = k ∧ ∀ i, -(C : ℤ) ≤ l i}.Finite := (Set.finite_Icc (fun _ => -(C : ℤ)) fun _ => k + m * C).subset fun l hl => ⟨hl.2, fun i => by
    have := Finset.single_le_sum (f := fun i => l i + C) (fun i _ => by have := hl.2 i; omega) (Finset.mem_univ i)
    simp only [Finset.sum_add_distrib, hl.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    show l i ≤ k + m * C; omega⟩
  refine ⟨fun k => ∑ l ∈ (fin k).toFinset, ((q v : ℂ) ^ twoRhoPairing l * qs v (0 - (n - m) / 2) ^ k) • ν.mapDomain (diagPow L.ϖ l * ·), fun k hk => Finset.sum_eq_zero fun l hl => ?_, fun A hA hC k => ?_⟩
  · have hl := (fin k).mem_toFinset.1 hl
    exact absurd ((Finset.sum_le_sum fun i _ => hl.2 i).trans_eq hl.1) (by simpa using hk)
  rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul]), show coeff L n A k = _ from tsum_subtype {l : Fin m → ℤ | ∑ i, l i = k} (cell L.μ L.ϖ (power n A 0)), tsum_eq_sum (s := (fin k).toFinset) fun l hl => ?_]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl := ((fin k).mem_toFinset.1 hl).1
    rw [Set.indicator_of_mem (by exact hl), cell_power', H A hA, hl, Finsupp.sum_smul_index (by simp), Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul, mul_add]), act, mul_right_comm, Finsupp.mul_sum]
    simp only [mul_assoc]
  · refine Set.indicator_apply_eq_zero.2 fun h1 => ?_
    rw [cell_const L (a := 0) fun o ho => ?_, mul_zero]
    by_contra h0
    exact hl ((fin k).mem_toFinset.2 ⟨h1, hC l o ho (left_ne_zero_of_mul h0)⟩)

theorem ratio_unique {β F F'} (h : IsRatio L.μ L.ϖ n β A F) (h' : IsRatio L.μ L.ϖ n β A F') : F = F' := (s_laurent K v).same 0 _ h.1 _ h'.1 fun s hs => (h.2.2 s hs).trans (h'.2.2 s hs).symm
theorem ratio_star {β F} (h : IsRatio L.μ L.ϖ n β A F) : IsRatio L.μ L.ϖ n (β.map conj) (star A) fun s => conj (F (conj s)) := ⟨((s_laurent K v).bar _ h.1).1, converges_congr h.2.1 fun g => norm_star _, fun s hs => by
    beta_reduce
    rw [h.2.2 _ (by simpa using hs), star_eq, map_mul]
    congr 1
    simp [eulerFactorPolynomial, map_multiset_prod, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_conj]⟩
theorem le_norm_eul {β : Multiset ℂ} (h : ∀ z ∈ β, ‖z‖ ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1) : (1 - ‖x‖) ^ β.card ≤ ‖eulerFactorPolynomial β x‖ := by
  induction β using Multiset.induction with
  | empty => simp [eulerFactorPolynomial]
  | cons z β ih =>
    rw [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    refine mul_le_mul (le_trans ?_ (norm_sub_norm_le _ _)) (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (pow_nonneg (sub_nonneg.2 hx) _) (norm_nonneg _)
    rw [norm_one, norm_mul]
    exact sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg _) (h z (Multiset.mem_cons_self _ _))) _
theorem eul_ne_zero {β : Multiset ℂ} (h : ∀ z ∈ β, ‖z‖ ≤ 1) (hs : 0 < s.re) : eulerFactorPolynomial β (qs v s) ≠ 0 := by
  have : ‖qs v s‖ < 1 := by rw [Equation.norm_residueCardCpow]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_q (by linarith)
  exact norm_pos_iff.1 ((pow_pos (sub_pos.2 this) _).trans_le (le_norm_eul h this.le))
theorem eps_eq (w : ℂ) (a : ℕ) (s : ℂ) : w * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s) = w * qs v (-(1 / 2)) ^ (a : ℤ) * qs v s ^ (a : ℤ) := by
  have q0 : 0 < q v := one_pos.trans one_lt_q
  rw [← zpow_natCast (q v), sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.2 (zpow_ne_zero _ q0.ne')), ← EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, EpsilonFactors₂.Loc.cpow_neg_eq_residueCpow_zpow, neg_neg, mul_assoc]

end Zeta
end GeneralLinearForms.LocalBijection
