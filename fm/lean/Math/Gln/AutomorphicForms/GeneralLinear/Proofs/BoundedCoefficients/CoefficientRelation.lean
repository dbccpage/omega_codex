import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.LocalFunctionalEquation.Main
import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalFunctionalEquationCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (q_gt small_level_mono_of_norm_le act_single pack)

theorem redR (R : ℝ) (hR : 0 < R) (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ z : ℂ, z ≠ 0 → 0 < (P.rootMultiplicity z⁻¹ : ℤ) - Q.rootMultiplicity z⁻¹ → ‖z‖ ≤ R) :
    ∃ (g P₂ Q₁ : ℂ[X]) (a : ℕ), g ≠ 0 ∧ P = g * (X ^ a * P₂) ∧ Q = g * Q₁ ∧ ∀ x : ℂ, ‖x‖ < R⁻¹ → P₂.eval x ≠ 0 := by
  have hg : EuclideanDomain.gcd P Q ≠ 0 := fun e => hP (EuclideanDomain.gcd_eq_zero_iff.1 e).1
  obtain ⟨P₁, h1⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q₁, h2⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hb := EuclideanDomain.gcd_eq_gcd_ab P Q
  generalize EuclideanDomain.gcdA P Q = A at hb
  generalize EuclideanDomain.gcdB P Q = B at hb
  generalize EuclideanDomain.gcd P Q = g at *
  have hP1 : P₁ ≠ 0 := fun e => hP (by rw [h1, e, mul_zero])
  have hQ1 : Q₁ ≠ 0 := fun e => hQ (by rw [h2, e, mul_zero])
  have hc : P₁ * A + Q₁ * B = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one]; conv_rhs => rw [hb, h1, h2]
    ring
  obtain ⟨P₂, e, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P₁ hP1 0
  refine ⟨g, P₂, Q₁, P₁.rootMultiplicity 0, hg, ?_, h2, fun x hx hz => ?_⟩
  · have e' : P₁ = X ^ P₁.rootMultiplicity 0 * P₂ := by simpa using e
    rw [← e']; exact h1
  have hx0 : x ≠ 0 := fun e0 => hn (by subst e0; exact dvd_iff_isRoot.2 hz)
  have r1 : P₁.IsRoot x := by rw [e]; simp [IsRoot.def, hz]
  have r2 : ¬ Q₁.IsRoot x := fun r => by
    have := congrArg (eval x) hc
    simp [r1.eq_zero, r.eq_zero] at this
  have := h x⁻¹ (inv_ne_zero hx0) (by
    rw [inv_inv, h1, h2, rootMultiplicity_mul (mul_ne_zero hg hP1), rootMultiplicity_mul (mul_ne_zero hg hQ1), rootMultiplicity_eq_zero r2]
    have := (rootMultiplicity_pos hP1).2 r1
    push_cast; omega)
  rw [norm_inv, inv_le_comm₀ (norm_pos_iff.2 hx0) hR] at this
  linarith

theorem evR (R : ℝ) (hR : 0 < R) (r : ℝ) (hr : 0 < r) (a : ℤ → ℂ) (K : ℕ) (h0 : ∀ j : ℤ, j < -(K : ℤ) → a j = 0) (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν : ℕ => a ((ν : ℤ) - K) * x ^ ν)
    (P Q T : ℂ[X]) (N : ℕ) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ z : ℂ, z ≠ 0 → 0 < (P.rootMultiplicity z⁻¹ : ℤ) - Q.rootMultiplicity z⁻¹ → ‖z‖ ≤ R)
    (hrel : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → ((x ^ K)⁻¹ * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν) * P.eval (x / r) * x ^ N = Q.eval (x / r) * T.eval x) : EventuallyRecurrentNoZeroInDisc (r * R⁻¹) a := by
  obtain ⟨g, P₂, Q₁, n, hg, rfl, rfl, hz⟩ := redR R hR P Q hP hQ h
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨ρ1, hρ1, hoff⟩ := GeneralLinearForms.Proofs₂.LocalIntertwiningSeries.off_fin (g.roots.toFinset.image fun x => x * r)
  set P₃ := P₂.comp (C (r : ℂ)⁻¹ * X) with hP3
  set T₃ := C ((r : ℂ) ^ n) * Q₁.comp (C (r : ℂ)⁻¹ * X) * T with hT3
  have e3 : ∀ x, P₃.eval x = P₂.eval (x / r) := fun x => by rw [hP3, eval_comp]; simp [div_eq_inv_mul]
  have H := GeneralLinearForms.Proofs₂.LocalIntertwiningSeries.laurent_coeff_sum_eq a K h0 (min ρ ρ1) (lt_min hρ hρ1) (fun x hx => hs x (lt_of_lt_of_le hx (min_le_left _ _))) (P₃.natDegree + 1) (T₃.natDegree + 1)
    P₃.coeff T₃.coeff (fun i => i) (fun b => (b : ℤ) - (N + n : ℕ)) (fun x hx0 hx => by
      have hg0 : g.eval (x / r) ≠ 0 := by
        intro e
        apply hoff x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
        rw [Finset.mem_image]
        exact ⟨x / r, by rw [Multiset.mem_toFinset, mem_roots hg]; exact e, div_mul_cancel₀ _ hr0⟩
      have h3 := hrel x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
      have s1 : ∑ i ∈ Finset.range (P₃.natDegree + 1), P₃.coeff i * x ^ (i : ℤ) = P₂.eval (x / r) := by
        rw [← e3, eval_eq_sum_range]; simp
      have s2 : ∑ b ∈ Finset.range (T₃.natDegree + 1), T₃.coeff b * x ^ ((b : ℤ) - (N + n : ℕ)) = T₃.eval x * (x ^ (N + n))⁻¹ := by
        rw [eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
      have s3 : T₃.eval x = (r : ℂ) ^ n * Q₁.eval (x / r) * T.eval x := by rw [hT3, eval_mul, eval_mul, eval_comp]; simp [div_eq_inv_mul]
      rw [s1, s2, s3]
      simp only [eval_mul, eval_pow, eval_X] at h3
      generalize ((x ^ K)⁻¹ * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν) = A at h3 ⊢
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hx0)]
      apply mul_left_cancel₀ hg0
      have e4 : (r : ℂ) ^ n * (x / r) ^ n = x ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hr0]
      rw [pow_add, ← e4]
      linear_combination (r : ℂ) ^ n * h3)
  refine ⟨P₃, T₃.natDegree + 1, fun x hx => ?_, fun j hj => ?_⟩
  · rw [e3]
    refine hz _ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr, mul_comm]; exact hx
  · rw [H j]
    refine Finset.sum_eq_zero fun b hb => if_neg ?_
    have := Finset.mem_range.1 hb
    push_cast; omega

theorem local_functional_equation_scaled_radius (hq1 : NumberFieldPlaces.St_q1) (hb : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hd : AdelicAnalysis.St_dif) (hs5 : ExistsHeckeSumOfTranslates) (hfpT : WhittakerFactorisationExtends) (hzrT : UnramifiedPlacesFactoredIntegral) (heval : St_eval) (hcutv : ExistsCutoffVector) (hTl : RamifiedTwistLocalIntegralEntire) (hLz : LocalSeriesHolomorphicExtension)
    (hmgl : LocalWhittakerFactorModerateGrowth) (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker) (hp : AdelicAnalysis.St_psi) (hmat : ReductionTheory.St_mat) (hfkl : LocalWhittakerFactorHasLevel) (hpair : PairLocalSeriesRelation) (hprep : ExistsPreparedData) (hgjY : GodementJacquetEquationIsobaricSum) (hchi : ExistsInfinitelyManyUnitaryTwists) (he1 : St_e1)
    (hLsf : St_Lsf) (hwsU : UniformWhittakerSupportBound)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (S : Finset (Pl k)) (a b : Sys k) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ'
    (Y : RealIsobaricSum k) (o' : Fin Y.r → ℂ → ℤ) (hm : 0 < m) (hv : v ∈ S) (hUn : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (hϖ : ∀ u, Unif u (ϖ u)) (hAA : AA 1 S a Φ) (hAA' : AA (-1) S b Ξ)
    (hFk : WhittakerFactorsAtPlace₂ v 1 Φ w κ) (hFk' : WhittakerFactorsAtPlace₂ v (-1) Ξ w' κ') (hY : ∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (a u) (b u))) (hGs : ∀ i, HasRationalZetaIntegral v (Y.f i) (o' i))
    (R : ℝ) (hR : 0 < R) (hz : ∀ z : ℂ, z ≠ 0 → 0 < ∑ i, o' i (z * (q v ^ Y.x i : ℝ)) → ‖z‖ ≤ R) (μ₀ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ) (μ₀' : GL (Fin m) (v.adicCompletion k) →₀ ℂ)
    (hCN : HasCompactSupportModUnipotent fun x : GL (Fin m) _ => act μ₀ w (th (up m.le_succ x))) : EventuallyRecurrentNoZeroInDisc (√(q v) * R⁻¹) (AdaptedFunctions.cf v (ϖ v) (act μ₀ w) (act μ₀' w')) := by
  have hq := q_gt v
  have n1 : w 1 * κ 1 ≠ 0 := by have := hAA.one; rwa [hFk.1, map_one] at this
  have n2 : w' 1 * κ' 1 ≠ 0 := by have := hAA'.one; rwa [hFk'.1, map_one] at this
  have hκ : κ ≠ 0 := fun h => n1 (by simp [h])
  have hκ' : κ' ≠ 0 := fun h => n2 (by simp [h])
  obtain ⟨M, -, hM⟩ := hAA.lev
  obtain ⟨M', -, hM'⟩ := hAA'.lev
  obtain ⟨r₁, hr₁⟩ := hAA.mg
  obtain ⟨r₂, hr₂⟩ := hAA'.mg
  obtain ⟨hWw, t, ht, hS⟩ := hfkl k v _ 1 Φ w κ M hr₁.1 hAA.inv hM hFk hκ
  obtain ⟨hWw', t', ht', hS'⟩ := hfkl k v _ (-1) Ξ w' κ' M' hr₂.1 hAA'.inv hM' hFk' hκ'
  have hMw := hmgl k v _ r₁ 1 Φ w κ hr₁ hFk hκ
  have hMw' := hmgl k v _ r₂ (-1) Ξ w' κ' hr₂ hFk' hκ'
  obtain ⟨t₀, a1, a2, a3, a4⟩ := t3 t t' ht ht'
  have hSw := small_level_mono_of_norm_le hS a3
  have hSw' := small_level_mono_of_norm_le hS' a4
  have ht0 : t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ 1 * ev v x) = 1 := ⟨a1, a2, fun x hx => addChar_eq_one_of_norm_le_one₃ hb hp v x (hx.trans a2)⟩
  obtain ⟨μv, V, hCut⟩ := hcutv k v m 1 (ϖ v) t₀ one_ne_zero hm (hϖ v) a1 a2 ht0.2.2
  obtain ⟨P, Q, ρ, hP, hQ, hρ, -, hrel, hdiv⟩ := hpair k v m 1 S a b ϖ Φ Ξ w w' κ κ' t₀ μv V Y o' hm hv hUn hϖ hAA hAA' hFk hFk' ht0 hSw hSw' hCut hY hGs
  obtain ⟨r, Φ₁, κ₁, hPD⟩ := hprep k v m 1 S a b ϖ Φ Ξ w w' κ κ' t₀ hm hv hUn hϖ hAA hAA' hFk hFk' ht0 hSw hSw'
  obtain ⟨Pg, Qg, A, B, -, hQg, -, hG⟩ := hgjY k v S Y (tn a b) o' hv hY hGs
  obtain ⟨Z, hZinf, hZ⟩ := hchi k v S (m + ∑ i, (Y.f i).n) hv
  obtain ⟨ζ, hζ⟩ := hZinf.nonempty
  obtain ⟨hn, χ, T, e, hTw⟩ := hZ ζ hζ
  obtain ⟨E₁, E₂, E₃, op, j, j', σ, E, hE, dE, hE'⟩ := ev4 hq1 hb hcmp hd hs5 hfpT hzrT heval hcutv hTl hLz hmgl hthl hactl k v m 1 S a b r ϖ Φ₁ Ξ w w' κ₁ κ' t₀ μv V _ T χ e ζ hPD hCut
    (Nat.le_add_right _ _) hTw hn μ₀ μ₀'
  obtain ⟨Zf, cc, bb, σ', hJ⟩ := hG T _ χ e ζ hTw (fun i => le_trans (Finset.single_le_sum (f := fun i => (Y.f i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _))
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨-, -, n3⟩ := he1 k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' hE hJ hQg hζ0 hPD.zr.1 hPD.zr.2
  have dE3 := hE.2.2.1
  have hK0 : V * w 1 * w' 1 ≠ 0 := mul_ne_zero (mul_ne_zero hCut.1 hPD.w1.1) hPD.w1.2
  have H := fun (s : ℂ) (hs : max σ σ' < s.re) => (hJ.2.2.2 s (lt_of_le_of_lt (le_max_right _ _) hs)).elim fun L h => h.elim fun L' h =>
    hE' s (lt_of_le_of_lt (le_max_left _ _) hs) L L' h.1 h.2.1
  obtain ⟨N, hN⟩ := exists_abs_sum_le_of_cn hb hmat v (hϖ v) hCN
  obtain ⟨T₀, hT₀⟩ := exists_polynomial_of_laurent_finite (Lc v (ϖ v) fun h => (act μ₀ w ∘ th) (up m.le_succ h) * (act μ₀' w' ∘ th) h * 1) N fun j hj => by
    by_contra hn
    refine hj (GeneralLinearForms.Proofs₂.VanishingCriterionNormDet.Lc_zero hcmp v _ j fun l hl κ hκ => ?_)
    by_contra h0
    exact hn (hl ▸ hN l κ hκ fun e => h0 (by simp only [Function.comp]; rw [e]; simp))
  have gl := glob hq ζ hζ0 E E₃ (LocalPairPowerSeries v (ϖ v) (act μ₀ w ∘ th) (act μ₀' w' ∘ th) fun _ => 1) dE dE3 T₀ N _ _ hT₀ fun s hs => (H s hs).2
  obtain ⟨t1, ht1, p1, p2, p3, p4, p5, p6⟩ := two hactl v m 1 t₀ w w' μ₀ μ₀' a1 hWw hSw hMw hWw' hSw' hMw'
  obtain ⟨K', ρ₁, f, hρ₁, df, hf, -⟩ := hLz k v m 1 (ϖ v) t1 _ _ one_ne_zero hm (hϖ v) ht1 p1 p2 p3 p4 p5 p6
  obtain ⟨K, ρ₂, hρ₂, s1, s2, s3⟩ := GeneralLinearForms.Proofs₂.LocalIntertwiningSeries.series hLsf hwsU v m 1 (ϖ v) t1 one_ne_zero hm (hϖ v) ht1 _ _ ⟨p1, p3, p2⟩ ⟨p4, p6, p5⟩
  generalize V * w 1 * w' 1 = K₀ at *
  have c2 : ∀ D : ℂ[X], Continuous fun x : ℂ => D.eval (x / (√(q v) : ℝ)) := fun D => D.continuous.comp (continuous_id.div_const _)
  obtain ⟨ρ₃, hρ₃, hle, h3⟩ := loc hq ζ hn E₃ (fun x => f x * (P.eval (x / (√(q v) : ℝ)) * x ^ N) - x ^ K' * (Q.eval (x / (√(q v) : ℝ)) * (K₀ * T₀.eval x))) dE3 n3 (min ρ ρ₁) (max σ σ') (lt_min hρ hρ₁)
    (((df.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _))).mul ((c2 P).mul (continuous_pow N)).continuousOn).sub
      ((continuous_pow K').mul ((c2 Q).mul (continuous_const.mul T₀.continuous))).continuousOn) fun s hs hx => by
      have e1 := (H s hs).1
      have e2 := gl s
      have hx0 := x0 hq hζ0 (-(s - 1 / 2))
      have e3 := hrel _ hx0 (lt_of_lt_of_le hx (min_le_left _ _))
      have e4 := hf _ hx0 (lt_of_lt_of_le hx (min_le_right _ _))
      generalize ζ * (q v : ℂ) ^ (-(s - 1 / 2)) = x at *
      rw [e4]
      linear_combination (-(x ^ K' * P.eval (x / (√(q v) : ℝ)) * x ^ N)) * e1 + x ^ K' * x ^ N * E s * e3 + x ^ K' * Q.eval (x / (√(q v) : ℝ)) * K₀ * e2
  have ec : AdaptedFunctions.cf v (ϖ v) (act μ₀ w) (act μ₀' w') = Lc v (ϖ v) fun h => act μ₀ w (up m.le_succ h) * act μ₀' w' h * 1 := by
    unfold AdaptedFunctions.cf; simp only [mul_one]
  rw [ec]
  refine evR R hR _ (Real.sqrt_pos.2 (by linarith)) _ K s1 (min ρ₂ ρ₃) (lt_min hρ₂ hρ₃) (fun x hx => s2 x (lt_of_lt_of_le hx (min_le_left _ _))) P Q (C K₀ * T₀) N hP hQ
    (fun z h0 h => hz z h0 (by rw [← hdiv z h0]; exact h)) fun x hx0 hx => ?_
  have e5 := h3 x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  rw [hf x hx0 (lt_of_lt_of_le hx ((min_le_right _ _).trans (hle.trans (min_le_right _ _))))] at e5
  rw [← s3 x hx0, eval_mul, eval_C]
  apply mul_left_cancel₀ (pow_ne_zero K' hx0)
  linear_combination e5

end GeneralLinearForms.Proofs₂.LocalFunctionalEquationCoefficients
