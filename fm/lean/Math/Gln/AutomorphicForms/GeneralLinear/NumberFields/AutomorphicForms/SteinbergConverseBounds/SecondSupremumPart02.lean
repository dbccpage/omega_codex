import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumPart01
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.Continuation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.StepFunctions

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
variable {E : Type} [Field E] [NumberField E] {r n : ℕ} {S : Finset (Place E)} {v : Place E}

theorem vol_ball {t : Loc v} (ht : t ≠ 0) (c : Loc v) : volume (Metric.closedBall c ‖t‖) = ‖t‖ₑ := by
  have := volume_mul t (Metric.closedBall 0 1)
  rw [smul_closedBall' ht, smul_zero, mul_one, volume_ball, mul_one] at this
  rw [Measure.addHaar_closedBall_center, this]

theorem entry {d : E} (hd : SelfDual (localAdditiveCharacter₂ d v)) {h : GA r E → ℂ} (hh : Integrable h .haar) {z : GA r E → Loc v} (hz : Continuous z)
    (c : Loc v) {t : Loc v} (ht : t ≠ 0) {ε : ℝ} (H : ∀ ρ, ‖ρ‖ ≤ ‖t⁻¹‖ → ‖∫ y, h y * localAdditiveCharacter₂ d v (ρ * z y) ∂.haar‖ ≤ ε) :
    ‖∫ y, {y | ‖z y - c‖ ≤ ‖t‖}.indicator h y ∂.haar‖ ≤ ε := by
  have t0 := norm_pos_iff.2 (inv_ne_zero ht)
  have vb := vol_ball (inv_ne_zero ht) 0
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Loc v) ‖t⁻¹‖)) := isFiniteMeasure_restrict.2 (by rw [vb]; simp)
  have n1 (x) : ‖localAdditiveCharacter₂ d v x‖ = 1 := norm_additiveCharacter₄ _
  have e : (‖t⁻¹‖ : ℂ) * ∫ y, {y | ‖z y - c‖ ≤ ‖t‖}.indicator h y ∂.haar =
      ∫ ρ in Metric.closedBall 0 ‖t⁻¹‖, localAdditiveCharacter₂ d v (-(ρ * c)) * ∫ y, h y * localAdditiveCharacter₂ d v (ρ * z y) ∂.haar := by
    have := integral_integral_swap (μ := .haar) (ν := volume.restrict (Metric.closedBall (0 : Loc v) ‖t⁻¹‖))
      (f := fun y ρ => h y * 1 * localAdditiveCharacter₂ d v (ρ * (z y - c))) ((hh.mul_prod (integrable_const 1)).mul_bdd (c := 1)
        (continuous_localAdditiveCharacter₂.comp (continuous_snd.mul ((hz.comp continuous_fst).sub continuous_const))).aestronglyMeasurable
        (.of_forall fun _ => (n1 _).le))
    simp only [← integral_const_mul]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; funext y
      rw [integral_const_mul, Lemma.integral_ball hd (inv_ne_zero ht), Set.indicator_apply, norm_mul, norm_inv]
      simp only [Set.mem_ofPred_eq, inv_mul_le_one₀ (norm_pos_iff.2 ht)]
      split_ifs <;> simp [mul_comm]
    · congr 1; funext ρ; congr 1; funext y
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall (0 : Loc v) ‖t⁻¹‖) (C := ε)
    (f := fun ρ => localAdditiveCharacter₂ d v (-(ρ * c)) * ∫ y, h y * localAdditiveCharacter₂ d v (ρ * z y) ∂.haar) (by rw [vb]; simp) fun ρ hρ => by
      rw [norm_mul, n1, one_mul]; exact H ρ (mem_closedBall_zero_iff.1 hρ)
  rw [← e, Measure.real, vb, norm_mul, Complex.norm_real, norm_norm, toReal_enorm, mul_comm] at b
  exact le_of_mul_le_mul_right b t0

def SupremumMatrixSet (b : Place E → Fin r → ℝ) : Set (Mat r r E) := {ξ | (∀ i j, arch (ξ i j) = 0) ∧ ∀ v i j, ‖ev v (ξ j i)‖ ≤ b v i}
def cell₃ (t : Fin r → Loc v) : Set (GL (Fin r) (Loc v)) := {x | ∀ i j, ‖(x.1 - 1) i j‖ ≤ ‖t i‖}

variable {b : Place E → Fin r → ℝ} {t : ∀ v : Place E, Fin r → Loc v} {d : Place E → E}

theorem integrable_mul_psi_trace {h : GA r E → ℂ} (hh : Integrable h .haar) (ξ : Mat r r E) : Integrable (fun y => h y * psi (ξ * y.1).trace) .haar :=
  hh.mul_bdd (c := 1) (continuous_coe_psi.comp (continuous_const.matrix_mul Units.continuous_val).matrix_trace).aestronglyMeasurable
    (.of_forall fun _ => by simp)

theorem entries (hd : ∀ v, SelfDual (localAdditiveCharacter₂ (d v) v)) (ht : ∀ v i, t v i ≠ 0) (hb : ∀ v ∈ S, ∀ i, ‖ev v (algebraMap E _ (d v))‖ * ‖(t v i)⁻¹‖ ≤ b v i)
    {h : GA r E → ℂ} (hh : Integrable h .haar) {ε : ℝ} (H : ∀ ξ ∈ SupremumMatrixSet b, ‖∫ y, h y * psi (ξ * y.1).trace ∂.haar‖ ≤ ε)
    (J : Finset (Place E × Fin r × Fin r)) (hJ : ∀ p ∈ J, p.1 ∈ S) : ∀ ξ ∈ SupremumMatrixSet b,
    ‖∫ y, {y | ∀ p ∈ J, ‖((comp p.1 y).1 - 1) p.2.1 p.2.2‖ ≤ ‖t p.1 p.2.1‖}.indicator h y * psi (ξ * y.1).trace ∂.haar‖ ≤ ε := by
  induction J using Finset.induction_on with
  | empty => simpa using H
  | insert p J hp ih =>
    obtain ⟨v, i, j⟩ := p
    intro ξ hξ
    have c (v : Place E) (i j) : Continuous fun y : GA r E => (comp v y).1 i j := (Units.continuous_val.comp continuous_comp).matrix_elem i j
    have m : MeasurableSet {y : GA r E | ∀ p ∈ J, ‖((comp p.1 y).1 - 1) p.2.1 p.2.2‖ ≤ ‖t p.1 p.2.1‖} := by
      simp only [Set.ofPred_forall]
      exact J.measurableSet_biInter fun p _ => (isClosed_le ((c _ _ _).sub continuous_const).norm continuous_const).measurableSet
    have := entry (hd v) (integrable_mul_psi_trace (hh.indicator m) ξ) (c v i j) ((1 : Matrix _ _ _) i j) (ht v i) (ε := ε) fun ρ hρ => by
      have := ih (fun p hp => hJ p (by simp [hp])) (ξ + Matrix.single j i (algebraMap E _ (d v) * adeleAt v ρ)) ⟨fun a e => ?_, fun u a e => ?_⟩
      · convert this using 4 with y
        rw [add_mul, trace_add, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc, trace_single_mul, smul_eq_mul, mul_assoc (algebraMap E _ _)]
        have : adeleAt v ρ * y.1 i j = adeleAt v (ρ * (comp v y).1 i j) := Adele.ext (by simp [arch_adeleAt]) fun u => by
          by_cases e : u = v
          · subst e; simp [ev_adeleAt, RamanujanBound.Cusp.comp_apply]
          · simp [ev_adeleAt_ne e, -map_mul, (ev u).map_mul]
        rw [this]; rfl
      · rw [Matrix.add_apply, map_add, hξ.1, single_apply]; split_ifs <;> simp [arch_adeleAt]
      · rw [Matrix.add_apply, map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hξ.2 u a e) ?_)
        have b0 := (norm_nonneg _).trans (hξ.2 u a e)
        rw [single_apply]
        split_ifs with q
        · by_cases e : u = v
          · subst e
            rw [map_mul, ev_adeleAt, norm_mul, ← q.2]
            exact (mul_le_mul_of_nonneg_left hρ (norm_nonneg _)).trans (hb u (hJ (u, i, j) (by simp)) i)
          · rw [map_mul, ev_adeleAt_ne e]; simpa using b0
        · simpa using b0
    convert this using 4 with y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.forall_mem_insert, Matrix.sub_apply, ite_and]
    split_ifs <;> simp

theorem exists_small (r : ℕ) (v : Place E) : ∃ p : Loc v, p ≠ 0 ∧ ‖p‖ ≤ 1 ∧ ∀ x : Mv r v, (∀ i j, ‖(of x - 1) i j‖ ≤ ‖p‖) → ‖(of x).det‖ = 1 := by
  obtain ⟨δ, h0, h⟩ := Metric.continuousAt_iff.1 ((LocalHaarMeasure.continuous_det_of (K := Loc v) (n := r)).continuousAt (x := of.symm 1)) 1 one_pos
  obtain ⟨p, hp, p0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {(0 : Loc v)}ᶜ)
    (Metric.ball_mem_nhds 0 (lt_min h0 one_pos))).and self_mem_nhdsWithin).exists
  replace hp : ‖p‖ < min δ 1 := mem_ball_zero_iff.1 hp
  refine ⟨p, p0, (hp.trans_le (min_le_right _ _)).le, fun x hx => ?_⟩
  have := h (x := x) ((dist_pi_lt_iff h0).2 fun i => (dist_pi_lt_iff h0).2 fun j => by
    rw [dist_eq_norm]; exact (hx i j).trans_lt (hp.trans_le (min_le_left _ _)))
  rw [Equiv.apply_symm_apply, det_one, dist_eq_norm] at this
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (of x).det - 1) (y := 1) (by rw [norm_one]; exact this.ne)
  rw [sub_add_cancel, norm_one] at e
  rw [e, max_eq_right this.le]

section
variable {t : Fin r → Loc v} (h1 : ∀ i, ‖t i‖ ≤ 1) (h2 : ∀ x : Mv r v, (∀ i j, ‖(of x - 1) i j‖ ≤ ‖t i‖) → ‖(of x).det‖ = 1)
include h1 h2 in
theorem cell_K : cell₃ t ⊆ maximalCompact r v := fun x hx => LocalHaarMeasure.mem_K.2 ⟨fun i j => by
  have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hx i j).trans (h1 i)) (AdelicMatrixHeights.norm_one_le i j))
  rwa [Matrix.sub_apply, sub_add_cancel] at this, h2 (of.symm x.1) hx⟩

theorem meas_cell : MeasurableSet (cell₃ t) := by
  simp only [cell₃, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((Units.continuous_val.sub continuous_const).matrix_elem i j).norm continuous_const).measurableSet

include h1 h2 in
theorem mu_cell (h0 : ∀ i, t i ≠ 0) : ∏ i, ‖t i‖ ^ r ≤ (muAt r v).real (cell₃ t) := by
  have e : (fun x : GL (Fin r) (Loc v) => (of.symm x.1 : Mv r v)) '' cell₃ t =
      Set.univ.pi fun i => Set.univ.pi fun j => Metric.closedBall ((1 : Matrix _ _ _) i j) ‖t i‖ := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_closedBall_iff_norm]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
    · obtain ⟨y, rfl⟩ : x ∈ Set.range fun x : GL (Fin r) (Loc v) => of.symm x.1 := by
        rw [LocalHaarMeasure.range_val]; exact norm_pos_iff.1 ((h2 x h).symm ▸ one_pos)
      exact ⟨y, h, rfl⟩
  have m := LocalHaarMeasure.emb.measurableSet_image.2 (meas_cell (t := t))
  refine (ENNReal.ofReal_le_iff_le_toReal (((measure_mono (cell_K h1 h2)).trans LocalHaarMeasure.one.le).trans_lt ENNReal.one_lt_top).ne).1 ?_
  rw [muAt, Measure.smul_apply, LocalHaarMeasure.emb.comap_apply, withDensity_apply _ m,
    setLIntegral_congr_fun m (g := fun _ => 1) (by rintro _ ⟨x, hx, rfl⟩; simp [← ofReal_norm, show ‖x.1.det‖ = 1 from h2 (of.symm x.1) hx]),
    setLIntegral_one, smul_eq_mul, e, volume_pi_pi]
  simp only [volume_pi_pi, vol_ball (h0 _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left' (ENNReal.one_le_inv.2 LocalHaarMeasure.vol_U_le))
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
end

theorem ht_le (h1 : ∀ v i, 1 ≤ b v i) (h2 : ∀ v ∉ S, ∀ i, b v i = 1) {ξ} (hξ : ξ ∈ SupremumMatrixSet b) : ht ξ ≤ htInf (0 : Mat r r E) * ∏ v ∈ S, ∏ i, b v i := by
  have e : htInf ξ = htInf (0 : Mat r r E) := by
    rw [AdelicMatrixHeights.htInf_eq, AdelicMatrixHeights.htInf_eq]
    congr 1; funext w; congr 2; ext i j
    have := AdelicMatrixHeights.norm_evalInfinitePlace_le w (ξ i j)
    rw [hξ.1, norm_zero, norm_le_zero_iff] at this
    simp [this]
  rw [ZetaIntegralContinuation.ht_eq s_ht (T := S) fun v hv i j => (hξ.2 v j i).trans (h2 v hv j).le, e]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => AdelicMatrixHeights.htAt_nonneg _) fun v _ => AdelicMatrixHeights.htAt_le fun A hA => ?_)
    (zero_le_one.trans (AdelicMatrixHeights.one_le_htInf _))
  have := AdelicMatrixHeights.det_le' (A := ξ.map (ev v) + A) (u := 1) (w := b v) fun i j => by
    rw [Pi.one_apply, one_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hξ.2 v j i) ((hA i j).trans (h1 v j)))
  simpa using this

end GeneralLinearForms.Steinberg.SecondSupremumBound
