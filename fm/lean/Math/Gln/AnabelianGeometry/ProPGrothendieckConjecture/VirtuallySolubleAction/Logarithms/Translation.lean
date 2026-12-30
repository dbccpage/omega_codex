import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.RankOneFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleChart.UniformCoefficient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
abbrev dvL (p : ℕ) [Fact p.Prime] (I : Type) : Type := MvPowerSeries I ℤ_[p]
variable {p : ℕ} [hp : Fact p.Prime] {I : Type}
theorem powerSeries_induction_one_add_X_of_isClosed {P : dvL p I → Prop} (c : IsClosed {f | P f}) (h0 : ∀ a, P (C a)) (h1 : ∀ f g, P f → P g → P (f - g)) (h2 : ∀ f i, P f → P (f * (1 + X i))) (f) : P f := by
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on f c fun F => ?_
  induction F using MvPolynomial.induction_on with
  | C a => simpa using h0 a
  | add a b u v => simpa using h1 _ _ u (h1 _ _ (h0 0) v)
  | mul_X a i u => simpa [mul_add] using h1 _ _ (h2 _ i u) u
theorem padicComplex_norm_sub_le_of_le₃ {x y : ℂ_[p]} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
variable {e e' : dvL p I →+* ℂ_[p]}
theorem norm_map_one_add_X_eq_one (c : Continuous e) (i : I) : ‖e (1 + X i)‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (by simpa using norm_map_X_lt_one c i)
theorem norm_le_one_of_continuous_ringHom (c : Continuous e) : ∀ f, ‖e f‖ ≤ 1 := powerSeries_induction_one_add_X_of_isClosed (isClosed_le c.norm continuous_const) (fun a => by rw [continuous_ringHom_apply_C c, SenTheoryCharts.norm_zC₂]; exact a.norm_le_one)
  (fun f g a b => map_sub e f g ▸ padicComplex_norm_sub_le_of_le₃ a b) fun f i a => by rwa [map_mul, norm_mul, norm_map_one_add_X_eq_one c, mul_one]
theorem norm_map_lt_one_of_not_isUnit (c : Continuous e) {f} (m : ¬ IsUnit f) : ‖e f‖ < 1 := by
  have := isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := e) c (LinearTopology.isTopologicallyNilpotent_of_constantCoeff
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 (mt isUnit_iff_constantCoeff.2 m)))))
theorem exists_continuous_powerSeries_ringHom_X_eq (c : Continuous e) {s : ℂ_[p]} (h : ‖s‖ < 1) : ∃ E : PowerSeries (dvL p I) →+* ℂ_[p], Continuous E ∧ (∀ a, E (PowerSeries.C a) = e a) ∧ E PowerSeries.X = s := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  have cφ : Continuous (e.codRestrict S fun z => mem_closedBall_zero_iff.2 (norm_le_one_of_continuous_ringHom c z)) := c.subtype_mk _
  have he : HasEval fun _ : Unit => (⟨s, mem_closedBall_zero_iff.2 h.le⟩ : S) := ⟨fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one h, by simp [cofinite_eq_bot]⟩
  refine ⟨S.subtype.comp (eval₂Hom cφ he), continuous_subtype_val.comp (coe_eval₂Hom cφ he ▸ continuous_eval₂ cφ he), fun a => ?_, ?_⟩
  · show S.subtype (eval₂Hom cφ he (C a)) = _
    rw [coe_eval₂Hom, eval₂_C]; rfl
  · show S.subtype (eval₂Hom cφ he (X ())) = _
    rw [coe_eval₂Hom, eval₂_X]; rfl
theorem norm_binomial_sub_linear_le_sq {κ : ℤ_[p] → ℂ_[p]} (c : Continuous κ) {ε : ℂ_[p]} (h : ∀ n : ℕ, κ n = (1 + ε) ^ n) (l : ‖ε‖ < 1) (a : ℤ_[p]) : ‖κ a - 1 - zC p a * ε‖ ≤ ‖ε‖ ^ 2 := by
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_le ((c.sub continuous_const).sub (continuous_padicInt_to_padicComplex₂.mul continuous_const)).norm continuous_const) fun n => ?_
  rw [h, map_natCast]
  induction n with
  | zero => simp
  | succ n b =>
    rw [show (1 + ε) ^ (n + 1) - 1 - (n + 1 : ℕ) * ε = (1 + ε) * ((1 + ε) ^ n - 1 - n * ε) - -(n * ε ^ 2) by push_cast; ring]
    refine padicComplex_norm_sub_le_of_le₃ (by rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt_one (by simpa using l), one_mul]) ?_
    rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
def dvB (I : Type) (a : ℤ_[p]) : PowerSeries (dvL p I) := PowerSeries.binomialSeries _ a
theorem continuous_binomialSeries₂ : Continuous (dvB (p := p) I) := continuous_pi fun d => ((PadicInt.continuous_choose (d ())).smul (continuous_const (y := (1 : dvL p I)))).congr fun _ => rfl
theorem binomialSeries_natCast (n : ℕ) : dvB I (n : ℤ_[p]) = (1 + PowerSeries.X) ^ n := PowerSeries.binomialSeries_nat n
theorem continuous_powerSeries_derivative : Continuous (CompatibilityTheory.PowerSeries.derivative (dvL p I)) := continuous_pi fun d =>
  Continuous.congr ((WithPiTopology.continuous_coeff _ (.single () (d () + 1))).mul continuous_const) fun f => (PowerSeries.coeff_derivative f (d ())).symm.trans (DFunLike.congr_fun (PowerSeries.coeff_def rfl) _)
theorem one_add_X_mul_derivative_binomialSeries (a : ℤ_[p]) : (1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative (R := _) (dvB I a) = PowerSeries.C (C a) * dvB I a := by
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq (continuous_const.mul (continuous_powerSeries_derivative.comp continuous_binomialSeries₂)) ((WithPiTopology.continuous_C.comp WithPiTopology.continuous_C).mul continuous_binomialSeries₂)) fun n => ?_
  rw [binomialSeries_natCast, Derivation.leibniz_pow]
  cases n <;> simp [pow_succ]
  ring
variable [Fintype I]
theorem padicInt_pi_monoidHom_ext_of_continuous {M : Type} [CommMonoid M] [TopologicalSpace M] [T2Space M] {ψ ψ' : Multiplicative (I → ℤ_[p]) →* M} (c : Continuous ψ) (c' : Continuous ψ') (h : ∀ i, ψ (ofAdd (Pi.single i 1)) = ψ' (ofAdd (Pi.single i 1))) : ψ = ψ' := by
  refine MonoidHom.ext fun t => (DenseRange.piMap fun _ : I => PadicInt.denseRange_natCast (p := p)).induction_on (p := fun t => ψ (ofAdd t) = ψ' (ofAdd t)) t.toAdd (isClosed_eq (c.comp continuous_ofAdd) (c'.comp continuous_ofAdd)) fun n => ?_
  rw [show Pi.map (fun _ => Nat.cast) n = ∑ i, n i • (Pi.single i 1 : I → ℤ_[p]) from funext fun j => by simp [Finset.sum_apply, Pi.single_apply]]
  simp only [ofAdd_sum, ofAdd_nsmul, map_prod, map_pow, h]
theorem exists_character_single_eq_one_add_X : ∃ χ : Multiplicative (I → ℤ_[p]) →* dvL p I, Continuous χ ∧ ∀ i, χ (ofAdd (Pi.single i 1)) = 1 + X i := by
  choose f cf hf using exists_padic_power_one_add_X (p := p) (I := I)
  refine ⟨∏ i, (f i).comp (Pi.evalAddMonoidHom _ i).toMultiplicative, ?_, fun k => ?_⟩
  · refine Continuous.congr ?_ fun y => (MonoidHom.finsetProd_apply _ _ y).symm
    exact continuous_finsetProd _ fun i _ => (cf i).comp (continuous_apply i)
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [n]) (by simp)]
    simp [hf]
omit [Fintype I] in
theorem klD_mul_one_add_X (i j : I) (f : dvL p I) : onePlusXMulPderiv i (f * (1 + X j)) = (1 + X j) * (onePlusXMulPderiv i f + if i = j then f else 0) := by
  rw [onePlusXMulPderiv_mul]
  split_ifs with h
  · simp [h, onePlusXMulPderiv]; ring
  · simp [onePlusXMulPderiv, pderiv_X_of_ne (Ne.symm h)]
theorem taylor_norm_sub_first_order_term_le_sq (c : Continuous e) (c' : Continuous e') {h : I → ℂ_[p]} {δ : ℝ} (d0 : 0 ≤ δ) (l : ∀ i, ‖h i‖ ≤ δ) (k : ∀ i, e' (1 + X i) = e (1 + X i) * (1 + h i)) :
    ∀ f, ‖e' f - e f - ∑ i, h i * e (onePlusXMulPderiv i f)‖ ≤ δ ^ 2 := by
  refine powerSeries_induction_one_add_X_of_isClosed (isClosed_le ((c'.sub c).sub (continuous_finsetSum _ fun i _ => continuous_const.mul (c.comp (continuous_onePlusXMulPderiv i)))).norm continuous_const) (fun a => by simp [continuous_ringHom_apply_C c, continuous_ringHom_apply_C c', onePlusXMulPderiv, d0]) (fun f g a b => ?_) fun f j a => ?_
  · convert padicComplex_norm_sub_le_of_le₃ a b using 2
    simp only [onePlusXMulPderiv, map_sub, mul_sub, Finset.sum_sub_distrib]; ring
  · have s : ‖∑ i, h i * e (onePlusXMulPderiv i f)‖ ≤ δ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d0 fun i _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_continuous_ringHom c _)).trans (l i)
    have : e' (f * (1 + X j)) - e (f * (1 + X j)) - ∑ i, h i * e (onePlusXMulPderiv i (f * (1 + X j))) = e' (1 + X j) * (e' f - e f - ∑ i, h i * e (onePlusXMulPderiv i f)) - -(e (1 + X j) * (h j * ∑ i, h i * e (onePlusXMulPderiv i f))) := by
      simp only [klD_mul_one_add_X, map_mul, k, map_add e (onePlusXMulPderiv _ _), apply_ite e, map_zero, mul_left_comm (h _), ← Finset.mul_sum, mul_add (h _), Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [this]
    refine padicComplex_norm_sub_le_of_le₃ (by rwa [norm_mul, norm_map_one_add_X_eq_one c', one_mul]) ?_
    rw [norm_neg, norm_mul, norm_map_one_add_X_eq_one c, one_mul, norm_mul, sq]
    exact mul_le_mul (l j) s (norm_nonneg _) d0
def dvD (f : dvL p I) : (I → ℤ_[p]) →ₗ[ℤ_[p]] dvL p I := Fintype.linearCombination ℤ_[p] fun i => onePlusXMulPderiv i f
theorem directionalDeriv_eq_sum_onePlusXMulPderiv (f : dvL p I) (a) : dvD f a = ∑ i, C (a i) * onePlusXMulPderiv i f := by simp [dvD, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem norm_directionalDeriv_le_of_translate_zero (c : Continuous e) (c' : Continuous e') {f} (z : e f = 0) (z' : e' f = 0) {κ : ℤ_[p] → ℂ_[p]} (cκ : Continuous κ) {ε : ℂ_[p]} (h : ∀ n : ℕ, κ n = (1 + ε) ^ n) (l : ‖ε‖ < 1) (n : ε ≠ 0)
    {a : I → ℤ_[p]} (k : ∀ i, e' (1 + X i) = e (1 + X i) * κ (a i)) : ‖e (dvD f a)‖ ≤ ‖ε‖ := by
  have b := norm_binomial_sub_linear_le_sq cκ h l
  have t := taylor_norm_sub_first_order_term_le_sq c c' (h := fun i => κ (a i) - 1) (norm_nonneg ε) (fun i => by
    have := padicComplex_norm_sub_le_of_le₃ ((b (a i)).trans (pow_le_of_le_one (norm_nonneg _) l.le two_ne_zero)) (y := -(zC p (a i) * ε)) (by
      rw [norm_neg, norm_mul, SenTheoryCharts.norm_zC₂]; exact mul_le_of_le_one_left (norm_nonneg _) (a i).norm_le_one)
    simpa using this) (by simpa using k) f
  rw [z, z', sub_zero, zero_sub, norm_neg] at t
  have := padicComplex_norm_sub_le_of_le₃ t (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) (f := fun i => (κ (a i) - 1 - zC p (a i) * ε) * e (onePlusXMulPderiv i f)) (by positivity) fun i _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_continuous_ringHom c _)).trans (b _))
  rw [← Finset.sum_sub_distrib, show ∑ i, ((κ (a i) - 1) * e (onePlusXMulPderiv i f) - (κ (a i) - 1 - zC p (a i) * ε) * e (onePlusXMulPderiv i f)) = ε * e (dvD f a) by
    rw [directionalDeriv_eq_sum_onePlusXMulPderiv, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, continuous_ringHom_apply_C c]; ring, norm_mul, sq] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 n)
def isTranslationAlong (a : I → ℤ_[p]) (τ : dvL p I →+* PowerSeries (dvL p I)) : Prop := Continuous τ ∧ (∀ r, τ (C r) = PowerSeries.C (C r)) ∧ ∀ i, τ (1 + X i) = PowerSeries.C (1 + X i) * dvB I (a i)
theorem exists_isTranslationAlong (a : I → ℤ_[p]) : ∃ τ, isTranslationAlong a τ := by
  have := isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  obtain ⟨τ, c, k, l⟩ := y2_ev (I := I) (J := Unit) (S := dvL p I) (C.comp C) (WithPiTopology.continuous_C.comp WithPiTopology.continuous_C) (fun i => PowerSeries.C (1 + X i) * dvB I (a i) - 1) fun i =>
    WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (show constantCoeff (PowerSeries.constantCoeff _) = 0 by simp [dvB])
  exact ⟨τ, c, k, fun i => by rw [map_add, map_one, l, add_sub_cancel]⟩
variable {a : I → ℤ_[p]} {τ : dvL p I →+* PowerSeries (dvL p I)} (T : isTranslationAlong a τ)
include T
omit [Fintype I] in
theorem constantCoeff_translation (f) : PowerSeries.constantCoeff (τ f) = f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := PowerSeries.constantCoeff.comp τ) (e' := .id _) ((WithPiTopology.continuous_constantCoeff _).comp T.1) continuous_id fun i => by
  simpa [dvB] using congrArg PowerSeries.constantCoeff (T.2.2 i)) f
theorem one_add_X_mul_derivative_translation : ∀ f, (1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative (R := _) (τ f) = τ (dvD f a) := by
  simp only [directionalDeriv_eq_sum_onePlusXMulPderiv]
  refine powerSeries_induction_one_add_X_of_isClosed (isClosed_eq (continuous_const.mul (continuous_powerSeries_derivative.comp T.1)) (T.1.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_onePlusXMulPderiv i)))) (fun a => by simp [T.2.1, onePlusXMulPderiv]) (fun f g u v => ?_) fun f j u => ?_
  · simp only [onePlusXMulPderiv, map_sub, mul_sub, Finset.sum_sub_distrib] at u v ⊢
    rw [u, v]
  · simp only [klD_mul_one_add_X, mul_left_comm (C _), ← Finset.mul_sum, mul_add (C _), Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul, map_add τ (∑ _, _), ← u, T.2.2, T.2.1,
      Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C]
    linear_combination τ f * PowerSeries.C (1 + X j) * one_add_X_mul_derivative_binomialSeries (I := I) (a j)
theorem C_dvd_translation_of_dvd_directionalDeriv {f} (pf : Prime f) (z : e f = 0) (d : f ∣ dvD f a) : PowerSeries.C f ∣ τ f := by
  obtain ⟨u, d⟩ := d
  obtain ⟨v, hv⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries (dvL p I)))).2 (by simp) |>.exists_left_inv
  have k : PowerSeries.derivative (R := _) (τ f) = τ f * (v * τ u) := by
    have := one_add_X_mul_derivative_translation T f
    rw [d, map_mul] at this
    linear_combination v * this - PowerSeries.derivative (R := _) (τ f) * hv
  have : ∀ n, f ∣ PowerSeries.coeff n (τ f) := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    cases n with
    | zero => simp [constantCoeff_translation T]
    | succ n =>
      refine (pf.dvd_or_dvd (b := (n + 1 : dvL p I)) ?_).resolve_right fun w => ?_
      · rw [← PowerSeries.coeff_derivative, k, PowerSeries.coeff_mul]
        exact Finset.dvd_sum fun x m => (ih _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 m; omega)).mul_right _
      · have := map_dvd e w
        rw [z, zero_dvd_iff, map_add, map_natCast, map_one] at this
        exact Nat.cast_add_one_ne_zero n this
  choose q hq using this
  exact ⟨PowerSeries.mk q, PowerSeries.ext fun n => by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hq]⟩
end ProPGrothendieck.VirtuallySolubleAction
