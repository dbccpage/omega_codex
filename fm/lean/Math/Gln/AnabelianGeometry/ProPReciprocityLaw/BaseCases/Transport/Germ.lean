import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SmallDiscValues

set_option autoImplicit false

open scoped Manifold Topology Real
open UpperHalfPlane hiding I
open Derivative (normalizedDerivOfComplex)
open Filter MvPowerSeries MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Transport

variable {n q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} {f : ℍ → ℂ}

structure HasBoundedJets (j : ℂ →+* ℂ_[q]) (f : ℍ → ℂ) : Prop where
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  bounded : ∃ C : ℝ, ∀ m, ‖j (normalizedDerivOfComplex^[m] f UpperHalfPlane.I)‖ ≤ C

theorem taylorSum_at_zero (f : ℍ → ℂ) : taylorSum j f 0 = j (f UpperHalfPlane.I) := by
  rw [taylorSum, tsum_eq_single 0 fun m hm => by simp [hm]]
  simp

theorem iterate_deriv_const (c : ℂ) (m : ℕ) : normalizedDerivOfComplex^[m + 1] (fun _ => c) = 0 := by
  rw [Function.iterate_succ_apply, Derivative.normalizedDerivOfComplex_const]
  exact Function.iterate_fixed (Derivative.normalizedDerivOfComplex_const 0) m

theorem deriv_coe : normalizedDerivOfComplex (fun τ => (τ : ℂ)) = fun _ => (2 * π * Complex.I)⁻¹ := by
  funext τ
  rw [normalizedDerivOfComplex, (eventuallyEq_coe_comp_ofComplex τ.im_pos).deriv_eq, deriv_id, mul_one]

theorem hasBoundedJets_one : HasBoundedJets j fun _ => 1 :=
  ⟨mdifferentiable_const, 1, fun m => by cases m <;> simp [-Function.iterate_succ, iterate_deriv_const]⟩

theorem taylorSum_const_one (w : ℂ_[q]) : taylorSum j (fun _ => 1) w = 1 := by
  rw [taylorSum, tsum_eq_single 0 fun m hm => ?_]
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
    rw [iterate_deriv_const]
    simp

theorem hasBoundedJets_coe : HasBoundedJets j fun τ => (τ : ℂ) := by
  refine ⟨mdifferentiable_coe, max ‖j Complex.I‖ ‖j (2 * π * Complex.I)⁻¹‖, ?_⟩
  rintro (_ | _ | m)
  · exact le_max_left _ _
  · rw [Function.iterate_succ_apply, deriv_coe]
    exact le_max_right _ _
  · rw [Function.iterate_succ_apply, deriv_coe, iterate_deriv_const]
    simp

theorem taylorSum_coe (w : ℂ_[q]) :
    taylorSum j (fun τ => (τ : ℂ)) w = j Complex.I + j (2 * π * Complex.I)⁻¹ * w := by
  rw [taylorSum, tsum_eq_sum (s := Finset.range 2) fun m hm => ?_]
  · simp [Finset.sum_range_succ, deriv_coe]
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by rw [Finset.mem_range] at hm; omega⟩
    rw [Function.iterate_succ_apply, deriv_coe, iterate_deriv_const]
    simp

theorem HasBoundedJets.coeff_le (hf : HasBoundedJets j f) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ m, ‖j (normalizedDerivOfComplex^[m] f UpperHalfPlane.I) / m.factorial‖ ≤ C * q ^ m := by
  obtain ⟨C, hC⟩ := hf.bounded
  have h0 := (norm_nonneg _).trans (hC 0)
  refine ⟨C, h0, fun m => ?_⟩
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul (hC m) (W.fac m) (by positivity) h0

theorem HasBoundedJets.continuousAt (hf : HasBoundedJets j f) : ContinuousAt (taylorSum j f) 0 := by
  obtain ⟨C, h0, hC⟩ := hf.coeff_le
  have hq : (0 : ℝ) < q := one_pos.trans W.p1
  refine ContinuousOn.continuousAt ?_ (Metric.closedBall_mem_nhds 0 (ε := (2 * q)⁻¹) (by positivity))
  refine continuousOn_tsum (fun m => by fun_prop) (summable_geometric_two.mul_left C) fun m w hw => ?_
  rw [mem_closedBall_zero_iff] at hw
  rw [mul_div_right_comm, norm_mul, norm_pow]
  calc _ ≤ C * q ^ m * (2 * q : ℝ)⁻¹ ^ m := by gcongr; exact hC m
    _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; field_simp

def param (k : Fin n) (ξ : Fin n → ℂ) : ℍ := ofComplex (Complex.I + (2 * π * Complex.I)⁻¹ * ξ k)

variable (k : Fin n)

@[simp] theorem param_zero : param k 0 = UpperHalfPlane.I := by
  simpa [param] using ofComplex_apply UpperHalfPlane.I

theorem analyticAt_param (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : AnalyticAt ℂ (f ∘ param k) 0 := by
  have h : AnalyticAt ℂ (f ∘ ofComplex) Complex.I :=
    (UpperHalfPlane.mdifferentiable_iff.1 hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds (by simp))
  exact h.comp_of_eq (f := fun ξ : Fin n → ℂ => Complex.I + (2 * π * Complex.I)⁻¹ * ξ k)
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_id k))) (by simp)

theorem partialDeriv_comp_param (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ν : Fin n) : partialDerivAt ν (f ∘ param k) =ᶠ[𝓝 0]
    fun ξ => (Pi.single ν 1 : Fin n → ℂ) k * (normalizedDerivOfComplex f ∘ param k) ξ := by
  have hc : Continuous fun ξ : Fin n → ℂ => Complex.I + (2 * π * Complex.I)⁻¹ * ξ k := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually (isOpen_upperHalfPlaneSet.mem_nhds (by simp))] with ξ hξ
  have h := ((UpperHalfPlane.mdifferentiable_iff.1 hf).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hξ)).hasDerivAt.comp_hasFDerivAt ξ
    (((hasFDerivAt_apply (𝕜 := ℂ) k ξ).const_mul (2 * π * Complex.I)⁻¹).const_add Complex.I)
  rw [partialDerivAt, HasFDerivAt.fderiv (f := f ∘ param k) h, Function.comp_apply, normalizedDerivOfComplex, param,
    ofComplex_apply_of_im_pos hξ]
  change _ * (_ * (Pi.single ν 1 : Fin n → ℂ) k) = _
  ring

theorem coeff_param_succ (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (d : Fin n →₀ ℕ) (ν : Fin n) :
    coeff (d + Finsupp.single ν 1) (W.T j (f ∘ param k)) = j ((Pi.single ν 1 : Fin n → ℂ) k) *
      coeff d (W.T j (normalizedDerivOfComplex f ∘ param k)) / (d ν + 1 : ℕ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 (d ν).succ_ne_zero), ← W.coeff_pderiv_mvPowerSeries, ← W.taylorSeries_partialDeriv j (analyticAt_param k hf),
    W.T_congr j (partialDeriv_comp_param k hf ν),
    W.T_cm j _ (analyticAt_param k (Derivative.normalizedDerivOfComplex_mdifferentiable hf)), coeff_C_mul]

theorem coeff_param_single (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (m : ℕ) :
    coeff (Finsupp.single k m) (W.T j (f ∘ param k)) =
      j (normalizedDerivOfComplex^[m] f UpperHalfPlane.I) / m.factorial := by
  induction m generalizing f with
  | zero => rw [Finsupp.single_zero, W.T_zero]; simp
  | succ m ih =>
    rw [Finsupp.single_add, coeff_param_succ k hf,
      ih (Derivative.normalizedDerivOfComplex_mdifferentiable hf)]
    simp [Nat.factorial_succ, div_div, mul_comm]

theorem coeff_param_eq_zero (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {d : Fin n →₀ ℕ}
    (hd : d ∉ Set.range (Finsupp.single k)) : coeff d (W.T j (f ∘ param k)) = 0 := by
  obtain ⟨ν, hν, hd⟩ : ∃ ν, ν ≠ k ∧ d ν ≠ 0 := by
    by_contra! h
    exact hd ⟨d k, Finsupp.ext fun ν => by by_cases hν : ν = k <;> simp [hν, h]⟩
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hd)),
    coeff_param_succ k hf]
  simp [hν]

theorem HasBoundedJets.coeff_param_le (hf : HasBoundedJets j f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d, ‖coeff d (W.T j (f ∘ param k))‖ ≤ C * q ^ d.degree := by
  obtain ⟨C, h0, hC⟩ := hf.coeff_le
  refine ⟨C, h0, fun d => ?_⟩
  by_cases hd : d ∈ Set.range (Finsupp.single k)
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_param_single k hf.holomorphic, Finsupp.degree_single]
    exact hC m
  · rw [coeff_param_eq_zero k hf.holomorphic hd, norm_zero]
    positivity

theorem HasBoundedJets.convergent (hf : HasBoundedJets j f) : f ∘ param k ∈ W.GermsWithSeriesIn j (W.Cv n q) := by
  obtain ⟨C, h0, hC⟩ := hf.coeff_param_le k
  refine ⟨analyticAt_param k hf.holomorphic, ((eventually_ge_atTop C).and
    (eventually_ge_atTop (q : ℝ))).mono fun c ⟨h, h'⟩ d => (hC d).trans ?_⟩
  have := h0.trans h
  rw [pow_succ']
  gcongr

theorem HasBoundedJets.scaled (hf : HasBoundedJets j f) {t : ℂ} (ht : ‖j t‖ * q ≤ 1) (ξ : Fin n → ℂ_[q]) :
    (f ∘ param k) ∘ (t • ·) ∈ W.BB j n ∧
      S.ev ξ (W.T j ((f ∘ param k) ∘ (t • ·))) = taylorSum j f (j t * ξ k) := by
  have ha := analyticAt_param k hf.holomorphic
  obtain ⟨C, h0, hC⟩ := hf.coeff_param_le k
  refine ⟨⟨ha.comp_of_eq (W.analyticAt_const_smul_id t 0) (smul_zero t), C, fun d => ?_⟩, ?_⟩
  · rw [W.scale j t d _ ha, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hC d) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_of_le_one_right h0 (pow_le_one₀ (by positivity) ht)
  · simp only [S.ev, W.scale j t _ _ ha]
    rw [← (Finsupp.single_injective k).tsum_eq fun d hd => by_contra fun h => hd ?_]
    · refine tsum_congr fun m => ?_
      have h : S.mo ξ (Finsupp.single k m) = ξ k ^ m := by simp [S.mo, Finsupp.single_apply]
      rw [coeff_param_single k hf.holomorphic, h, Finsupp.degree_single, smul_eq_mul]
      ring
    · simp [coeff_param_eq_zero k hf.holomorphic h]

theorem eval_convergent {σ : Type} {θ : σ → ℍ → ℂ} (hθ : ∀ s, HasBoundedJets j (θ s))
    (F : MvPolynomial σ ℂ) : (fun ξ => F.eval fun s => θ s (param k ξ)) ∈ W.GermsWithSeriesIn j (W.Cv n q) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa using W.const_mem_convergentGerms c
  | add F G hF hG => simp only [map_add]; exact add_mem hF hG
  | mul_X F s hF => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hF ((hθ s).convergent k)

theorem quotient_convergent {F G H : Fn n} (hF : F ∈ W.GermsWithSeriesIn j (W.Cv n q)) (hH : H ∈ W.GermsWithSeriesIn j (W.Cv n q))
    (h0 : H 0 ≠ 0) (h : ∀ᶠ ξ in 𝓝 0, G ξ * H ξ = F ξ) : G ∈ W.GermsWithSeriesIn j (W.Cv n q) := by
  refine W.of_congr (mul_mem hF (W.inv_entry_mem_convergent_germs (M := fun ξ => Matrix.of fun _ _ : Fin 1 => H ξ)
    (fun _ _ => hH) (by simpa) 0 0)) ?_
  filter_upwards [h, hH.1.continuousAt.eventually_ne h0] with ξ h h0
  simp [← h, h0]

theorem eventually_relations {K₀ : IntermediateField ℚ ℂ} {g l : ℕ} {Φ : Raw K₀ n g} (hΦ : Φ.Fam l)
    (hn : 0 < n) {c : ℍ → Fin n → ℂ} (hc : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c · i))
    (hz : c UpperHalfPlane.I ∈ Φ.T) {σ : Type} {θ : σ → ℍ → ℂ} (hθ : ∀ s, HasBoundedJets j (θ s))
    (hy : ∀ i, ∃ F H : MvPolynomial σ ℂ, H.eval (θ · UpperHalfPlane.I) ≠ 0 ∧
      ∀ τ, c τ ∈ Φ.T → Φ.y (c τ) i * H.eval (θ · τ) = F.eval (θ · τ)) :
    ∀ᶠ w in 𝓝 0, ∃ x, Φ.Near j (c UpperHalfPlane.I) x ∧
      ∀ G ∈ Φ.SlowGrowthSubring j (c UpperHalfPlane.I), ∀ G' ∈ Φ.SlowGrowthSubring j (c UpperHalfPlane.I), ∀ f f',
        HasBoundedJets j f → HasBoundedJets j f' → (∀ τ, c τ ∈ Φ.T → G (c τ) * f τ = G' (c τ) * f' τ) →
        Φ.val j (c UpperHalfPlane.I) x G * taylorSum j f w =
          Φ.val j (c UpperHalfPlane.I) x G' * taylorSum j f' w := by
  let k : Fin n := ⟨0, hn⟩
  have ha : AnalyticAt ℂ (c ∘ param k) 0 := analyticAt_pi_iff.2 fun i => analyticAt_param k (hc i)
  have hT : ∀ᶠ ξ in 𝓝 0, c (param k ξ) ∈ Φ.T :=
    (W.tend ha (by simp)).eventually (hΦ.dom.1.mem_nhds hz)
  have hcv (i) :
      (fun ξ => Φ.y (c (param k ξ)) i - Φ.y (c UpperHalfPlane.I) i) ∈ W.GermsWithSeriesIn j (W.Cv n q) := by
    obtain ⟨F, H, h0, h⟩ := hy i
    exact sub_mem (quotient_convergent (eval_convergent k hθ F) (eval_convergent k hθ H)
      (by simpa using h0) (hT.mono fun ξ => h _)) (W.const_mem_convergentGerms _)
  obtain ⟨a, hsm, ht⟩ :=
    ((eventually_all.2 fun i => W.eventually_isSmallOnDisc_comp_smul (hcv i) one_half_pos).and (W.small j q)).exists
  have ht0 := W.pk0 j a
  generalize (q : ℂ) ^ a = t at hsm ht ht0
  filter_upwards [Metric.ball_mem_nhds _ (norm_pos_iff.2 ht0)] with w hw
  have hξ : ‖fun _ : Fin n => w / j t‖ < 1 := (pi_norm_const_le _).trans_lt (by
    rwa [norm_div, div_lt_one (norm_pos_iff.2 ht0), ← mem_ball_zero_iff])
  obtain ⟨x, hx, hval⟩ := W.pull hΦ hz (ha.comp_of_eq (W.analyticAt_const_smul_id t 0) (smul_zero t)) (by simp)
    one_half_pos.le one_half_lt_one hsm hξ
  have key {G f} (hG : G ∈ Φ.SlowGrowthSubring j (c UpperHalfPlane.I)) (hf : HasBoundedJets j f) :
      Φ.val j (c UpperHalfPlane.I) x G * taylorSum j f w = S.ev (fun _ : Fin n => w / j t)
        (W.T j fun ξ => G (c (param k (t • ξ))) * f (param k (t • ξ))) := by
    obtain ⟨h₁, h₂⟩ := hval G hG
    obtain ⟨h₃, h₄⟩ := hf.scaled k ht fun _ => w / j t
    rw [mul_div_cancel₀ _ ht0] at h₄
    rw [← h₂, ← h₄, ← S.ev_mul hξ (S.boundedSeries_hasPolynomialGrowthCoeff ⟨_, h₁.2⟩) (S.boundedSeries_hasPolynomialGrowthCoeff ⟨_, h₃.2⟩), ← W.T_mul j h₁.1 h₃.1]
    rfl
  refine ⟨x, fun i => (hx i).2.trans_lt one_half_lt_one, fun G hG G' hG' f f' hf hf' h => ?_⟩
  rw [key hG hf, key hG' hf',
    W.T_congr j (((W.tend (W.analyticAt_const_smul_id t 0) (smul_zero t)).eventually hT).mono fun ξ => h _)]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Transport
