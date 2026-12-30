import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.TubeShift
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.RegularityAndShear
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4

theorem exp_poly_tendsto (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun R : ℕ => Real.exp (-c * (R : ℝ) ^ 2) * (1 + 4 * (R : ℝ)) ^ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun R : ℕ => c * (R : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).const_mul ((5 / c) ^ k)
  rw [mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun R => by positivity) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  simp only [Function.comp]
  have hRR : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
  have e1 : Real.exp (-c * (R : ℝ) ^ 2) ≤ Real.exp (-(c * R)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hRR hc.le])
  have e2 : (1 + 4 * (R : ℝ)) ^ k ≤ (5 / c) ^ k * (c * R) ^ k := by
    have e5 : 5 / c * (c * R) = 5 * (R : ℝ) := by field_simp
    rw [← mul_pow, e5]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  calc Real.exp (-c * (R : ℝ) ^ 2) * (1 + 4 * (R : ℝ)) ^ k ≤ Real.exp (-(c * R)) * ((5 / c) ^ k * (c * R) ^ k) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem gauss_int {m : ℕ} (c : ℝ) (hc : 0 < c) : Integrable fun t : Fin m → ℝ => ∏ a, Real.exp (-c * t a ^ 2) := by
  have h0 : Integrable (fun t : Fin m → ℝ => ∏ a, Real.exp (-c * t a ^ 2)) (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun _ s => Real.exp (-c * s ^ 2)) fun _ => integrable_exp_neg_mul_sq hc
  rw [volume_pi]; exact h0

set_option maxHeartbeats 800000 in
theorem shift_common {m : ℕ} (H : (Fin m → ℂ) → ℂ) (σ M : ℝ) (hσM : σ ≤ M)
    (hd : ∀ t : Fin m → ℝ, ∃ U : Set ℂ, IsOpen U ∧ (∀ w : ℂ, σ ≤ w.re → w.re ≤ M → w ∈ U) ∧
      DifferentiableOn ℂ (fun w => H (fun a => w + t a * I)) U)
    (c C : ℝ) (hc : 0 < c) (hC : ∀ x ∈ Icc σ M, ∀ t : Fin m → ℝ, ‖H (fun a => x + t a * I)‖ ≤ C * ∏ a, Real.exp (-c * t a ^ 2))
    (hmeas : ∀ x ∈ Icc σ M, AEStronglyMeasurable (fun t : Fin m → ℝ => H (fun a => x + t a * I)) volume) :
    ∫ t : Fin m → ℝ, H (fun a => σ + t a * I) = ∫ t : Fin m → ℝ, H (fun a => M + t a * I) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have e : ∀ t : Fin 0 → ℝ, (fun a => (σ : ℂ) + t a * I) = fun a => (M : ℂ) + t a * I := fun t => funext fun a => a.elim0
    simp only [e]
  have hint : ∀ x ∈ Icc σ M, Integrable (fun t : Fin m → ℝ => H (fun a => x + t a * I)) := by
    intro x hx
    refine ((gauss_int c hc).const_mul C).mono' (hmeas x hx) (Eventually.of_forall fun t => hC x hx t)
  set y := M - σ
  set F : (Fin m → ℂ) → ℂ := fun v => H (fun a => v a + σ)
  have hP : ∀ (t : Fin m → ℝ) (w : ℂ), F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then w else 0) =
      H (fun a => (w + σ) + t a * I) := by
    intro t w; simp only [F, Finset.mem_univ, if_true]; congr 1; funext a; ring
  have hbox : ∀ R : ℕ, ‖(∫ t in Set.univ.pi (fun _ : Fin m => Set.Icc (-(R : ℝ)) R), H (fun a => σ + t a * I)) -
      ∫ t in Set.univ.pi (fun _ : Fin m => Set.Icc (-(R : ℝ)) R), H (fun a => M + t a * I)‖ ≤
      2 * y * (|C| * Real.exp (-c * (R : ℝ) ^ 2)) * ∏ _a : Fin m, (1 + 2 * |(R : ℝ) - -(R : ℝ)|) ^ 2 := by
    intro R
    have key := ArtinGalois.FactorConvergenceClaims.shear_holds m Finset.univ (fun _ => -(R : ℝ)) (fun _ => R) F y (|C| * Real.exp (-c * (R : ℝ) ^ 2))
      (by simp only [y]; linarith) (by positivity) (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩)
    simp only at key
    have e0 : ∀ t : Fin m → ℝ, F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then ((0 : ℝ) : ℂ) else 0) =
        H (fun a => σ + t a * I) := fun t => by rw [hP]; congr 1; funext a; push_cast; ring
    have ey : ∀ t : Fin m → ℝ, F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then ((y : ℝ) : ℂ) else 0) =
        H (fun a => M + t a * I) := fun t => by rw [hP]; congr 1; funext a; simp only [y]; push_cast; ring
    have h1 : ∀ x ∈ ({0, y} : Set ℝ), IntegrableOn
        (fun t : Fin m → ℝ => F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then ((x : ℝ) : ℂ) else 0))
        (Set.univ.pi fun _ : Fin m => Set.Icc (-(R : ℝ)) R) := by
      intro x hx
      have hx' : x + σ ∈ Icc σ M := by
        have hy : y = M - σ := rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h <;> rw [h] <;> constructor <;> linarith
      have : (fun t : Fin m → ℝ => F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then ((x : ℝ) : ℂ) else 0)) =
          fun t => H (fun a => ((x + σ : ℝ) : ℂ) + t a * I) := by
        funext t; rw [hP]; congr 1; funext a; push_cast; ring
      rw [this]; exact (hint _ hx').integrableOn
    have h2 : ∀ t : Fin m → ℝ, ∃ U : Set ℂ, IsOpen U ∧ (∀ w : ℂ, 0 ≤ w.re → w.re ≤ y → w ∈ U) ∧
        DifferentiableOn ℂ (fun w => F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then w else 0)) U := by
      intro t
      obtain ⟨U, hU, hUs, hUd⟩ := hd t
      refine ⟨(fun w => w + σ) ⁻¹' U, hU.preimage (continuous_id.add continuous_const), fun w h1 h2 => ?_, ?_⟩
      · exact hUs _ (by simp; linarith) (by simp only [y] at h2; simp; linarith)
      · have : (fun w => F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then w else 0)) =
            (fun w => H (fun a => w + t a * I)) ∘ (fun w => w + σ) := by funext w; simp only [Function.comp, hP]
        rw [this]
        exact hUd.comp (differentiableOn_id.add_const _) (fun w hw => hw)
    have h3 : ∀ t ∈ Set.univ.pi (fun _ : Fin m => Set.Icc (-(R : ℝ)) R),
        (∃ a ∈ Finset.univ, t a = -(R : ℝ) ∨ t a = R) → ∀ x : ℝ, 0 ≤ x → x ≤ y →
        ‖F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then ((x : ℝ) : ℂ) else 0)‖ ≤ |C| * Real.exp (-c * (R : ℝ) ^ 2) := by
      intro t _ ⟨a₀, _, ha₀⟩ x hx0 hxy
      rw [hP]
      have hx' : x + σ ∈ Icc σ M := ⟨by linarith, by simp only [y] at hxy; linarith⟩
      have hb := hC (x + σ) hx' t
      simp only [Complex.ofReal_add] at hb ⊢
      refine le_trans hb ?_
      have hsq : t a₀ ^ 2 = (R : ℝ) ^ 2 := by rcases ha₀ with h | h <;> rw [h]; ring
      have hp : ∏ a, Real.exp (-c * t a ^ 2) ≤ Real.exp (-c * (R : ℝ) ^ 2) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀), hsq]
        have : ∏ a ∈ Finset.univ.erase a₀, Real.exp (-c * t a ^ 2) ≤ 1 :=
          Finset.prod_le_one₀ (fun a _ => (Real.exp_pos _).le) fun a _ => Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (t a)])
        exact le_trans (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le) (by rw [mul_one])
      have hp0 : 0 ≤ ∏ a, Real.exp (-c * t a ^ 2) := Finset.prod_nonneg fun a _ => (Real.exp_pos _).le
      calc C * ∏ a, Real.exp (-c * t a ^ 2) ≤ |C| * ∏ a, Real.exp (-c * t a ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hp0
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have k2 := key h1 h2 h3
    have e0' : ∀ t : Fin m → ℝ, F (fun a => (t a : ℂ) * I + if a ∈ Finset.univ then (0 : ℂ) else 0) =
        H (fun a => σ + t a * I) := fun t => by rw [hP]; congr 1; funext a; ring
    simp only [e0', ey] at k2
    exact k2
  have hlim : ∀ g : (Fin m → ℝ) → ℂ, Integrable g → Tendsto (fun R : ℕ =>
      ∫ t in Set.univ.pi (fun _ : Fin m => Set.Icc (-(R : ℝ)) R), g t) atTop (𝓝 (∫ t, g t)) := by
    intro g hg
    have hms : ∀ R : ℕ, MeasurableSet (Set.univ.pi fun _ : Fin m => Set.Icc (-(R : ℝ)) R) :=
      fun R => MeasurableSet.univ_pi fun _ => measurableSet_Icc
    simp_rw [← integral_indicator (hms _)]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) (fun R => (hg.1.indicator (hms R)))
      hg.norm (fun R => Eventually.of_forall fun t => norm_indicator_le_norm_self _ _) ?_
    refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖t‖⌉₊] with R hR
    have hin : t ∈ Set.univ.pi fun _ : Fin m => Set.Icc (-(R : ℝ)) R := by
      intro a _
      have h1 : |t a| ≤ ‖t‖ := by have := norm_le_pi_norm t a; rwa [Real.norm_eq_abs] at this
      have h2 : ‖t‖ ≤ R := le_trans (Nat.le_ceil _) (by exact_mod_cast hR)
      exact ⟨by linarith [neg_abs_le (t a)], by linarith [le_abs_self (t a)]⟩
    rw [Set.indicator_of_mem hin]
  have tσ := hlim _ (hint σ ⟨le_rfl, hσM⟩)
  have tM := hlim _ (hint M ⟨hσM, le_rfl⟩)
  have hB : Tendsto (fun R : ℕ => 2 * y * (|C| * Real.exp (-c * (R : ℝ) ^ 2)) *
      ∏ _a : Fin m, (1 + 2 * |(R : ℝ) - -(R : ℝ)|) ^ 2) atTop (𝓝 0) := by
    have e : ∀ R : ℕ, 2 * y * (|C| * Real.exp (-c * (R : ℝ) ^ 2)) * ∏ _a : Fin m, (1 + 2 * |(R : ℝ) - -(R : ℝ)|) ^ 2 =
        (2 * y * |C|) * (Real.exp (-c * (R : ℝ) ^ 2) * (1 + 4 * (R : ℝ)) ^ (2 * m)) := by
      intro R
      have hR2 : |(R : ℝ) - -(R : ℝ)| = 2 * R := by
        rw [show (R : ℝ) - -(R : ℝ) = 2 * R by ring]; exact abs_of_nonneg (by positivity)
      rw [hR2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      ring
    simp_rw [e]
    simpa using (exp_poly_tendsto c hc (2 * m)).const_mul (2 * y * |C|)
  have hle : ‖(∫ t : Fin m → ℝ, H (fun a => σ + t a * I)) - ∫ t : Fin m → ℝ, H (fun a => M + t a * I)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' ((tσ.sub tM).norm) hB hbox
  have := norm_le_zero_iff.1 hle
  exact sub_eq_zero.1 this

end ArtinGaloisProofs.a12_s4
