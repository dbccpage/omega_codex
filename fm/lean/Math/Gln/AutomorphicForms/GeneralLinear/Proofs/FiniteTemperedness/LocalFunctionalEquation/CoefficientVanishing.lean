import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.LocalFunctionalEquation.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.LocalSeriesExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (q_gt small_level_mono_of_norm_le act_single pack)

theorem local_functional_equation_sqrt_radius (hq1 : NumberFieldPlaces.St_q1) (hb : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hd : AdelicAnalysis.St_dif) (hs5 : ExistsHeckeSumOfTranslates) (hfpT : WhittakerFactorisationExtends) (hzrT : UnramifiedPlacesFactoredIntegral) (heval : St_eval) (hcutv : ExistsCutoffVector) (hTl : RamifiedTwistLocalIntegralEntire) (hLz : LocalSeriesHolomorphicExtension)
    (hmgl : LocalWhittakerFactorModerateGrowth) (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker) (hp : AdelicAnalysis.St_psi) (hmat : ReductionTheory.St_mat) (hfkl : LocalWhittakerFactorHasLevel) (hpair : PairLocalSeriesRelation) (hprep : ExistsPreparedData) (hgjY : GodementJacquetEquationIsobaricSum) (hchi : ExistsInfinitelyManyUnitaryTwists) (he1 : St_e1)
    (hLsf : St_Lsf) (hwsU : UniformWhittakerSupportBound)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (S : Finset (Pl k)) (a b : Sys k) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ'
    (Y : RealIsobaricSum k) (o' : Fin Y.r → ℂ → ℤ) (hm : 0 < m) (hv : v ∈ S) (hUn : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (hϖ : ∀ u, Unif u (ϖ u)) (hAA : AA 1 S a Φ) (hAA' : AA (-1) S b Ξ)
    (hFk : WhittakerFactorsAtPlace₂ v 1 Φ w κ) (hFk' : WhittakerFactorsAtPlace₂ v (-1) Ξ w' κ') (hY : ∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (a u) (b u))) (hGs : ∀ i, HasRationalZetaIntegral v (Y.f i) (o' i))
    (hz : ∀ z : ℂ, z ≠ 0 → 0 < ∑ i, o' i (z * (q v ^ Y.x i : ℝ)) → ‖z‖ ≤ 1) (μ₀ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ) (μ₀' : GL (Fin m) (v.adicCompletion k) →₀ ℂ)
    (hCN : HasCompactSupportModUnipotent fun x : GL (Fin m) _ => act μ₀ w (th (up m.le_succ x))) : EventuallyRecurrentNoZeroInDisc √(q v) (AdaptedFunctions.cf v (ϖ v) (act μ₀ w) (act μ₀' w')) := by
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
  refine ev0 _ (Real.sqrt_pos.2 (by linarith)) _ K s1 (min ρ₂ ρ₃) (lt_min hρ₂ hρ₃) (fun x hx => s2 x (lt_of_lt_of_le hx (min_le_left _ _))) P Q (C K₀ * T₀) N hP hQ
    (fun z h0 h => hz z h0 (by rw [← hdiv z h0]; exact h)) fun x hx0 hx => ?_
  have e5 := h3 x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  rw [hf x hx0 (lt_of_lt_of_le hx ((min_le_right _ _).trans (hle.trans (min_le_right _ _))))] at e5
  rw [← s3 x hx0, eval_mul, eval_C]
  apply mul_left_cancel₀ (pow_ne_zero K' hx0)
  linear_combination e5

end GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
