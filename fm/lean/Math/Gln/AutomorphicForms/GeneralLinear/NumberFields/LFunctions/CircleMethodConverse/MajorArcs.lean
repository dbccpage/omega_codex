import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.MajorArcCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights

noncomputable section
namespace GeneralLinearForms.Arcs.MajorArcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open TwistedChainBound RecursiveChain

lemma int_ker (hk : St_ker E) (D : Data E n) {a : ℕ → Place E → ℂ} (ha : Bdd a) (i : ℕ) (ξ : Mat (n + 1) (n + 1) E) :
    Integrable (ker (a i) D.φ (n + 2) ξ) .haar := by
  obtain ⟨C, h⟩ := hk (n + 1) (by omega) 1 le_rfl D.φ (n + 2) D.bump (by push_cast; linarith)
  simpa using int_good ((h a (fun _ => ξ) ha).1 i)

lemma claim (hh : St_ht E) (hk : St_ker E) (D : Data E n) {a : ℕ → Place E → ℂ} (ha : Bdd a) {A : ℝ} (hA : 0 ≤ A) (i : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ M ≥ (1 : ℝ), ∀ y ∈ arc M, ∀ f, Aut f → ∀ Δ ≥ (0 : ℝ),
      (∀ ξ, n2 (wt 0 * ops a D.φ (n + 2) ξ i f) ≤ .ofReal (Δ * hts ξ i ^ A)) →
      ‖S (D.chain a i) y f‖ ≤ C * Δ * M ^ (Module.finrank ℚ E * (i * (A + (n + 1)))) := by
  induction i with
  | zero =>
    have N := nice_chain hk D ha 0
    obtain ⟨Ω, c, hΩ⟩ := N.2.2 (1 / 2)
    have c' := c.inter_right (isClosed_boundedDeterminantSet₂ (T := 1 / 2))
    obtain ⟨B, hB⟩ := local_bound c' Set.inter_subset_right
    obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn N.1.continuousOn
    have s : ∀ g ∉ Ω ∩ boundedDeterminantSet₂ (n + 1) E (1 / 2), D.chain a 0 g = 0 := fun g hg => by
      by_contra e
      obtain ⟨y, hy⟩ := exists_of_integral_ne e
      have h1 := left_ne_zero_of_mul hy
      have m := Set.mem_of_indicator_ne_zero h1
      rw [Set.indicator_of_mem m] at h1
      have := D.narrow _ m h1
      rw [detPos_mul, detPos_upper, zero_add] at this
      exact hg ⟨hΩ g e (abs_le.1 this).2, this⟩
    refine ⟨|C| * B, by positivity, fun M _ y _ f hf Δ hΔ h => ?_⟩
    have h1 := hB f 1 hf.1.1 hf.2
    have h2 := h 0
    simp only [mul_one, detPos_one, ops, hts, Finset.range_zero, Finset.prod_empty, Real.one_rpow] at h1 h2
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_eq_enorm, S,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω ∩ boundedDeterminantSet₂ (n + 1) E (1 / 2)) fun g hg => by simp [s g hg]]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc _ ≤ ∫⁻ g in Ω ∩ boundedDeterminantSet₂ (n + 1) E (1 / 2), .ofReal |C| * ‖f g‖ₑ ∂.haar := by
          refine setLIntegral_mono' c'.measurableSet fun g hg => ?_
          rw [enorm_mul, ← ofReal_norm_eq_enorm, norm_mul, norm_majorArcChar, mul_one]
          gcongr
          exact (hC g hg.1).trans (le_abs_self C)
      _ ≤ .ofReal |C| * (B * .ofReal Δ) := by
          rw [lintegral_const_mul' _ _ (by simp)]; gcongr; exact h1.trans (by gcongr)
      _ = _ := by simp [ENNReal.ofReal_mul, mul_assoc]
  | succ i ih =>
    obtain ⟨C, C0, ih⟩ := ih
    obtain ⟨C₁, C1, hb⟩ := box_step D
    obtain ⟨N, N0, hN⟩ := (bruhat_cutoff D).dual.support
    obtain ⟨C₂, h2⟩ := hh.one (n + 1) N N0
    set d := Module.finrank ℚ E
    set I := ∫ b, ‖transform (adelicCutoffFunction D) b‖ * (1 + ‖fun i => arch (b i)‖) ^ (d * A)
    have I0 : 0 ≤ I := integral_nonneg fun b => by positivity
    refine ⟨C * |C₂| ^ A * C₁ ^ (d * (i * (A + (n + 1)))) * I * (C₁ ^ d * volume.real (cube E 1)) ^ (n + 1), by positivity,
      fun M hM y ⟨c, c0, hc, hy⟩ f hf Δ hΔ h => ?_⟩
    have M1 : M ≤ C₁ * M := le_mul_of_one_le_left (by linarith) C1
    refine (sep D (a i) (n + 2) (nice_chain hk D ha i).2.1 (int_ker hk D ha i 0) hf.1 y (B := box c (C₁ * M))
      (by rw [vol_box c0]; exact ENNReal.pow_lt_top isCompact_cube.measure_lt_top) (hb _ _ c M hc y hy)
      ((int_hat D (d * A)).const_mul (C * (Δ * (|C₂| ^ A * M ^ (d * A))) * (C₁ * M) ^ (d * (i * (A + (n + 1)))))) fun y' hy' b => ?_).trans_eq ?_
    · by_cases b0 : transform (adelicCutoffFunction D) b = 0
      · simp [b0]
      have h3 := (h2 c M y (-b) c0 hc fun j => ⟨hy j, by simpa using hN b b0 j⟩).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      have h4 : ‖fun i => arch ((-b) i)‖ = ‖fun i => arch (b i)‖ := by
        rw [← norm_neg]; congr 1; ext1; simp
      rw [h4] at h3
      have h5 := one_le_ht (vecMulVec y (-b))
      have h6 := ih (C₁ * M) (by linarith) y' ⟨c, c0, cube_mono M1 hc, hy'⟩ _ (ActionOperators.aut_act (int_ker hk D ha i (vecMulVec y (-b))) hf)
        (Δ * ht (vecMulVec y (-b)) ^ A) (by positivity) fun ξ => by
          have := h (Function.update ξ i (vecMulVec y (-b)))
          have e : ∀ j < i, Function.update ξ i (vecMulVec y (-b)) j = ξ j := fun j hj => Function.update_of_ne hj.ne _ _
          have := one_le_heights ξ i
          rw [ops, Function.update_self, ops_congr _ _ _ i e, hts, Finset.prod_range_succ, Function.update_self,
            Finset.prod_congr rfl fun j hj => congrArg ht (e j (Finset.mem_range.1 hj)), ← hts, Real.mul_rpow (by positivity) (by positivity)] at *
          rwa [mul_assoc, mul_comm (ht _ ^ A)]
      have h7 : ht (vecMulVec y (-b)) ^ A ≤ |C₂| ^ A * M ^ (d * A) * (1 + ‖fun i => arch (b i)‖) ^ (d * A) := by
        refine (Real.rpow_le_rpow (by positivity) h3 hA).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      calc _ ≤ ‖transform (adelicCutoffFunction D) b‖ * (C * (Δ * (|C₂| ^ A * M ^ (d * A) * (1 + ‖fun i => arch (b i)‖) ^ (d * A))) *
            (C₁ * M) ^ (d * (i * (A + (n + 1))))) := by
            gcongr; exact h6.trans (by gcongr)
        _ = _ := by ring
    · have M0 : 0 < M := by linarith
      rw [integral_const_mul, Measure.real, vol_box c0, ENNReal.toReal_pow, ← Measure.real, volume_cube (by positivity),
        Real.mul_rpow (by positivity) M0.le,
        show (d * ((i + 1 : ℕ) * (A + (n + 1))) : ℝ) = d * A + d * (i * (A + (n + 1))) + (d * (n + 1) : ℕ) by push_cast; ring,
        Real.rpow_add M0, Real.rpow_add M0, Real.rpow_natCast]
      ring

end GeneralLinearForms.Arcs.MajorArcs

namespace GeneralLinearForms.Arcs
open TwistedChainBound MajorArcs RamanujanBound.Change RamanujanBound.Cusp MeasureTheory
open scoped ComplexConjugate

theorem s_major {E : Type} [Field E] [NumberField E] (hh : St_ht E) (hk : St_ker E) : St_major E := by
  intro n D a ha θ hθ T
  obtain ⟨B, hB⟩ := T D.φ (n + 2) D.bump (by push_cast; linarith)
  refine ⟨(n + 1) * (|B| + (n + 1)), fun σ hσ => ?_⟩
  obtain ⟨C, hC⟩ := hB σ hσ
  obtain ⟨C', C0, h⟩ := claim hh hk D ha (A := θ * σ + |B|) (by positivity) (n + 1)
  refine ⟨C' * (|C| * Real.exp σ), fun M hM y hy x hx => ?_⟩
  have N := nice_chain hk D ha (n + 1)
  have c : Continuous (D.twisted a y) := (s_chain hk n D a ha).2.1.uncurry_left y
  have cw := cont_wt (r := n + 1) (E := E) x
  obtain ⟨K, hK⟩ := N.bound_tsum (x + 1)
  set F := wt x * D.twisted a y with hF
  have w1 : ∀ g : GA (n + 1) E, ‖wt x g‖ ≤ 1 := fun g => by rw [norm_wt]; simp
  have w0 : ∀ g : GA (n + 1) E, 1 < |detPos g - x| → wt x g = 0 := fun g hg => by rw [wt_eq, max_eq_right (by linarith)]; simp
  have bd : ∀ g, ‖F g‖ ≤ (boundedDeterminantSet₂ (n + 1) E (x + 1)).indicator (fun _ => |K|) g := fun g => by
    rcases lt_or_ge 1 |detPos g - x| with l | l
    · simp only [hF, Pi.mul_apply, w0 g l, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg K) g
    · obtain ⟨l1, l2⟩ := abs_le.1 l
      rw [Set.indicator_of_mem (mem_boundedDeterminantSet_iff.2 (abs_le.2 ⟨by linarith, by linarith⟩)), ← one_mul |K|]
      exact norm_mul_le_of_le (w1 g) ((hK g (by linarith) _ fun γ => by simp).trans (le_abs_self K))
  have Fc : Continuous F := cw.mul c
  have Fl : ∀ γ g, F (global γ * g) = F g := fun γ g => by simp [hF, wt_global, twisted_global]
  obtain ⟨w, hw⟩ := Spectral.exists_rep ((memLp_indicator_const 2 isClosed_boundedDeterminantSet₂.measurableSet |K| (.inr (vol_slab_lt_top _).ne)).mono'
    Fc.aestronglyMeasurable (.of_forall bd)) Fl
  have hf : Aut fun g => wt x g * conj (F g) := by
    refine ⟨⟨by fun_prop, 1 * |K|, fun g => norm_mul_le_of_le (w1 g) ?_⟩, fun γ g => by simp only [wt_global, Fl]⟩
    rw [Complex.norm_conj]
    exact (bd g).trans (Set.indicator_le_self' (fun _ _ => abs_nonneg K) g)
  have e : S (D.chain a (n + 1)) y (fun g => wt x g * conj (F g)) = inner ℂ w w := by
    obtain ⟨⟨f1, L, f2⟩, f3⟩ := hf
    rw [hw.inner hw, S, ← integral_vol_tsum ((N.2.1.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall (by simp))).mul_bdd f1.aestronglyMeasurable (.of_forall f2))]
    congr 1; ext g
    simp only [wt_global, Fl, tsum_mul_right]
    rw [← mul_assoc, mul_comm _ (wt x g)]; rfl
  have h1 := h M hM y hy _ hf (|C| * Real.exp σ * Real.exp (-σ * x) * ‖w‖) (by positivity) fun ξ => by
    have h2 := hC ξ 0 _ hf
    push_cast at h2
    refine h2.trans ?_
    have h3 := one_le_heights ξ (n + 1)
    have cd := continuous_detPos (n := n + 1) (E := E)
    refine (mul_le_mul (ENNReal.ofReal_le_ofReal (q := |C| * hts ξ (n + 1) ^ (θ * σ + |B|)) ?_)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := F) (c := Real.exp σ * Real.exp (-σ * x)) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun g => ?_) 2) zero_le zero_le).trans_eq ?_
    · gcongr <;> exact le_abs_self _
    · rcases lt_or_ge 1 |detPos g - x| with l | l
      · simp only [w0 g l, zero_mul, mul_zero, norm_zero]; positivity
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp, ← Real.exp_add, ← mul_assoc]
        gcongr
        refine (mul_le_of_le_one_right (by positivity) (w1 g)).trans (Real.exp_le_exp.2 ?_)
        have := (abs_le.1 l).1
        have := le_abs_self (detPos g)
        simp
        nlinarith
    · rw [hw.enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  rw [e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rw [n2, hw.enorm, ← ofReal_norm_eq_enorm]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (norm_nonneg w).eq_or_lt with z | z
  · rw [← z]; positivity
  · refine le_of_mul_le_mul_right ((sq ‖w‖).symm.trans_le (h1.trans_eq ?_)) z
    rw [show ((n + 1 : ℕ) : ℝ) * (θ * σ + |B| + (n + 1)) = (n + 1) * θ * σ + (n + 1) * (|B| + (n + 1)) by push_cast; ring]
    ring

end GeneralLinearForms.Arcs
