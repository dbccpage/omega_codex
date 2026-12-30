import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
section
open MeasureTheory Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
variable {X : Type*} [MeasurableSpace X] {H : X → ℂ → ℂ}
theorem meas_deriv (hd : ∀ x, Differentiable ℂ (H x)) (hm : ∀ s : ℂ, 1 < s.re → Measurable fun x => H x s) (k : ℕ) :
    ∀ s : ℂ, 1 < s.re → Measurable fun x => iteratedDeriv k (H x) s := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    intro s hs
    let t : ℕ → ℂ := fun j => s + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)
    have ht : Tendsto t atTop (𝓝[≠] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun j => ?_⟩
      · have h0 : Tendsto (fun j : ℕ => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [Function.comp_def] using this
        have := h0.const_add s
        rwa [add_zero] at this
      · have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        simp only [t, mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact this.ne'
    have hre : ∀ j, 1 < (t j).re := fun j => by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      simp only [t, Complex.add_re, Complex.ofReal_re]; linarith
    have e : ∀ x, Tendsto (fun j => slope (iteratedDeriv k (H x)) s (t j)) atTop (𝓝 (iteratedDeriv (k + 1) (H x) s)) := fun x => by
      have hdk : Differentiable ℂ (iteratedDeriv k (H x)) :=
        ((hd x).contDiff (n := ((k + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
      rw [iteratedDeriv_succ]
      exact (hasDerivAt_iff_tendsto_slope.1 (hdk s).hasDerivAt).comp ht
    refine measurable_of_tendsto_metrizable (f := fun j x => slope (iteratedDeriv k (H x)) s (t j)) (fun j => ?_) (tendsto_pi_nhds.2 e)
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    exact ((ih _ (hre j)).sub (ih _ hs)).const_mul _
theorem meas_ent (hd : ∀ x, Differentiable ℂ (H x)) (hm : ∀ s : ℂ, 1 < s.re → Measurable fun x => H x s) (s : ℂ) :
    Measurable fun x => H x s := by
  have e : ∀ x, Tendsto (fun N => ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ • (s - 2) ^ k • iteratedDeriv k (H x) 2)) atTop (𝓝 (H x s)) :=
    fun x => (Complex.hasSum_taylorSeries_of_entire (hd x) 2 s).tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ • (s - 2) ^ k • iteratedDeriv k (H x) 2)) (fun N => ?_) (tendsto_pi_nhds.2 e)
  refine Finset.measurable_sum _ fun k _ => ?_
  simp only [smul_eq_mul]
  exact ((meas_deriv hd hm k 2 (by simp)).const_mul _).const_mul _
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory
namespace EqualRankIntegral
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def JEc (μ : Measure (G K n)) (DP : Set (G K n)) (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))) (U : Subgroup (GF K n)) (L : ℕ) (x y c : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  0 < c ∧ ∀ φ φ' B B' Φ A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ 0 B' φ' → RapidDecayWithFourier Φ → Bd L k A Φ → Bd L k A (FT Φ) → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖E s‖ ≤ C * B * B' * A) ∧
      let R := c * ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁
      ‖R‖ ≤ C * B * B' ∧ ∀ s : ℂ,
      (1 < s.re → IntegrableOn (fun g => φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Φ s =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z))) ∧
      (s.re < 0 → EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s) =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)))
theorem exists_entireFamily_constants (h : EqualRankFunctionalEquation₃) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁ (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ)
    (hn : 0 < n) (hμ : μ.IsHaarMeasure) (hP : IsRationalFundamentalDomain (n - 1) μ DP) (hμ₁ : μ₁.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁)
    (hU : IsOpen (U : Set (GF K n))) (hL : 0 < L) : ∃ c k C, JEc μ DP μ₁ D₁ U L x y c k C :=
  (h K n μ DP μ₁ D₁ U L x y hn hμ hP hμ₁ hD hU hL).imp fun c => Exists.imp fun k => Exists.imp fun C h => h
section one
variable {μ : Measure (G K n)} {DP} {μ₁ : Measure (G1 K (Fin n))} {D₁} {U : Subgroup (GF K n)} {L : ℕ}
  {φ φ' : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {z : ℂ} {Q A₁ A₀ : ℂ → ℂ}
structure Dat (U : Subgroup (GF K n)) (L : ℕ) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z : ℂ) : Prop where
  sc : IsSmoothBoundedCuspidal φ
  fix : Fix U φ
  sc' : IsSmoothBoundedCuspidal φ'
  sb : RapidDecayWithFourier Φ
  bd : ∀ k : ℕ, ∃ A, Bd L k A Φ ∧ Bd L k A (FT Φ)
  z0 : z.re = 0
  cen : ∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)
def PolarPart₂ (Φ : AdelicRowVector K (Fin n) → ℂ) (z s : ℂ) : ℂ := FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)
def Kill (D₁ : Set (G1 K (Fin n))) (μ₁ : Measure (G1 K (Fin n))) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z : ℂ) (Q A₁ A₀ : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, (1 < s.re ∨ s.re < 0) → Q s * ((∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁) * PolarPart₂ Φ z s) =
    (∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁) * (FT Φ 0 * A₁ s - Φ 0 * A₀ s)
theorem bd0 {N : ℕ} {k A : ℝ} {Ψ : AdelicRowVector K (Fin n) → ℂ} (h : Bd N k A Ψ) : ‖Ψ 0‖ ≤ A := by
  have := (h 0).1
  have e : inf (0 : AdelicRowVector K (Fin n)) = 0 := rfl
  rwa [e, norm_zero, add_zero, Real.one_rpow, mul_one] at this
theorem H_ex (hq : Differentiable ℂ Q) (h1 : Differentiable ℂ A₁) (h0 : Differentiable ℂ A₀)
    (hc : ∀ x y, ∃ c k C, JEc μ DP μ₁ D₁ U L x y c k C) (d : Dat U L φ φ' Φ z) (hk : Kill D₁ μ₁ φ φ' Φ z Q A₁ A₀) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ s : ℂ, 1 < s.re → H s = Q s * EqualRankIntegral₂ μ DP φ φ' Φ s) ∧
      (∀ s : ℂ, s.re < 0 → H s = Q s * EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s)) ∧
      ∀ x y c k C, JEc μ DP μ₁ D₁ U L x y c k C → ∀ B B' A, RightDerivativesBounded₂ k B φ → RightDerivativesBounded₂ 0 B' φ' → Bd L k A Φ → Bd L k A (FT Φ) →
        ∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖H s‖ ≤ C * B * B' * A * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖) := by
  set pr : ℂ := ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁ with hpr
  have main : ∀ x y c k C, JEc μ DP μ₁ D₁ U L x y c k C → ∀ B B' A, RightDerivativesBounded₂ k B φ → RightDerivativesBounded₂ 0 B' φ' → Bd L k A Φ → Bd L k A (FT Φ) →
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ s : ℂ, 1 < s.re → H s = Q s * EqualRankIntegral₂ μ DP φ φ' Φ s) ∧
      (∀ s : ℂ, s.re < 0 → H s = Q s * EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s)) ∧
      ∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖H s‖ ≤ C * B * B' * A * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖) := by
    intro x y c k C h B B' A hB hB' hA hA'
    obtain ⟨E, Ed, Eb, Rb, Es⟩ := h.2 φ φ' B B' Φ A z d.sc d.fix hB d.sc' hB' d.sb hA hA' d.z0 d.cen
    have e : ∀ s : ℂ, (1 < s.re ∨ s.re < 0) → Q s * (E s + (c * pr) * PolarPart₂ Φ z s) =
        Q s * E s + (c * pr) * (FT Φ 0 * A₁ s - Φ 0 * A₀ s) := fun s hs => by
      have := hk s hs
      rw [← hpr] at this
      rw [mul_add, mul_assoc (c : ℂ) pr, mul_left_comm (Q s), this, mul_assoc (c : ℂ) pr]
    refine ⟨fun s => Q s * E s + (c * pr) * (FT Φ 0 * A₁ s - Φ 0 * A₀ s), (hq.mul Ed).add
      (((h1.const_mul _).sub (h0.const_mul _)).const_mul _), fun s hs => ?_, fun s hs => ?_, fun s a b => ?_⟩
    · rw [(Es s).1 hs |>.2]; exact (e s (.inl hs)).symm
    · rw [(Es s).2 hs]; exact (e s (.inr hs)).symm
    · have hA0 : 0 ≤ A := (norm_nonneg _).trans (bd0 hA)
      have b1 := Eb s a b
      have b2 : ‖(c * pr : ℂ)‖ ≤ C * B * B' := Rb
      have b3 := bd0 hA
      have b4 := bd0 hA'
      have hCB : 0 ≤ C * B * B' := (norm_nonneg _).trans b2
      calc _ ≤ ‖Q s‖ * ‖E s‖ + ‖(c * pr : ℂ)‖ * (‖FT Φ 0‖ * ‖A₁ s‖ + ‖Φ 0‖ * ‖A₀ s‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
            gcongr
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ ‖Q s‖ * (C * B * B' * A) + C * B * B' * (A * ‖A₁ s‖ + A * ‖A₀ s‖) := by gcongr
        _ = _ := by ring
  obtain ⟨c, k, C, hC⟩ := hc 0 1
  obtain ⟨B, hB⟩ := d.sc.bd k
  obtain ⟨B', hB'⟩ := d.sc'.bd 0
  obtain ⟨A, hA, hA'⟩ := d.bd k
  obtain ⟨H, Hd, H1, H2, -⟩ := main 0 1 c k C hC B B' A hB hB' hA hA'
  refine ⟨H, Hd, H1, H2, fun x y c k C h B B' A hB hB' hA hA' s a b => ?_⟩
  obtain ⟨H', Hd', H1', -, Hb⟩ := main x y c k C h B B' A hB hB' hA hA'
  have : H = H' := by
    refine (Hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq (Hd'.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
    rw [H1 s hs, H1' s hs]
  rw [this]; exact Hb s a b
end one
theorem int_ent {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {H : Y → ℂ → ℂ} (hd : ∀ y, Differentiable ℂ (H y))
    (hm : ∀ s : ℂ, 1 < s.re → Measurable fun y => H y s)
    (hb : ∀ a b : ℝ, ∃ (g : Y → ℝ) (P : ℂ → ℝ), Integrable g ν ∧ (∀ y, 0 ≤ g y) ∧ Continuous P ∧ ∀ y (s : ℂ), a ≤ s.re → s.re ≤ b → ‖H y s‖ ≤ g y * P s) :
    Differentiable ℂ fun s => ∫ y, H y s ∂ν := by
  have := holo_int (μ := ν) (G := fun s y => H y s) (U := univ) isOpen_univ (fun y => (hd y).differentiableOn)
    (fun s _ => (meas_ent hd hm s).aestronglyMeasurable) fun s₀ _ => ?_
  · exact differentiableOn_univ.1 this
  obtain ⟨g, P, gi, g0, Pc, h⟩ := hb (s₀.re - 1) (s₀.re + 1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall s₀ 1).exists_bound_of_continuousOn Pc.continuousOn
  refine ⟨fun y => g y * |M|, gi.mul_const _, Metric.closedBall s₀ 1, Metric.closedBall_mem_nhds _ one_pos, .of_forall fun y s hs => ?_⟩
  have d : |s.re - s₀.re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hs)
  have d' := abs_le.1 d
  refine (h y s (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (g0 y))
  exact (le_abs_self _).trans ((hM s hs).trans (le_abs_self _))
end EqualRankIntegral
end RankinSelbergTheory
end
end
