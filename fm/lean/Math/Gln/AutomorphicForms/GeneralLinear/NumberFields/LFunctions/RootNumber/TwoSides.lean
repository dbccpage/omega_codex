import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.UnitIdeles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence GeneralLinearForms.Proofs₂.GodementJacquetComparison

theorem two_sides_with_constants (hside : St_side) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {S : Finset (Pl k)} {μ : ∀ u : Pl k, Measure (u.adicCompletion k)} {f : Form k} {φ} {M D : (Ad k)ˣ} {c : Pl k → ℤ → ℂ} {P Q : Pl k → ℂ[X]} {g : Sys k}
    (hμ : ∀ u, (μ u).IsAddHaarMeasure) (hCl : InCuspidalClass f φ) (vec : MatrixZetaIntegrals.Vec S M g φ) (hD : IsDif D) (hDS : ∀ u ∉ S, ‖pv u D.val‖ = 1)
    (hall : ∀ u ∈ S, ‖pv u M.val‖ < 1 ∧ IsSimpleVector u M φ ∧ HasScalarZetaCoefficients u (μ u) f (c u) ∧ Rep u f.n (c u) (P u) (Q u)) : ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ A ≠ 0 ∧
    ∀ V T N χ e al aT (cz γ : ℂ) (ρ₀ : ℝ), V ∪ T = S → 0 < ρ₀ → UnitaryTwistSeveralPlaces V T M N μ f.n χ e e → Cos f.n T M N χ μ al aT (ρ₀ * γ) → (∀ y, TranslatedInnerProduct φ φ (blockScalarDiagonal f.n aT * y) = cz * TranslatedInnerProduct φ φ y) →
      Two S V g e (fun u X => (Q u).eval X) (fun u X => (P u).eval X) A B (conj (cz * χ aT ^ f.n) * γ) (f.n * ln aT) := by
  obtain ⟨ε, b, hb, hA0d, w₀, hw₀⟩ := s_LocalZetaFunction_St_a0D k f.n S M g φ f.pos vec
  obtain ⟨b', hb'c, hb'd, hft⟩ := s_LocalZetaFunction_St_ftB k f.n ε b hb
  have ht0 : ∀ u, pv u M.val ≠ 0 := fun u => (M.isUnit.map (pv u)).ne_zero
  have htp : ∀ u, 0 < ‖pv u M.val‖ := fun u => norm_pos_iff.2 (ht0 u)
  choose ρ hρ using s_LocalZetaFunction_St_chr k
  obtain ⟨ω, hω, hAu⟩ := exists_unitary_centralChar_automorphic vec
  have hN0 : TranslatedInnerProduct φ φ 1 ≠ 0 := fun h => vec.ne ((s_LocalZetaFunction_St_pi k f.n ω φ φ φ f.pos hω hAu hAu hAu).2.2.2.2.1 h)
  obtain ⟨p, hp, hpe⟩ : ∃ p : ℝ, 0 < p ∧ (p : ℂ) = TranslatedInnerProduct φ φ 1 := by
    have PI := s_LocalZetaFunction_St_pi k f.n ω φ φ φ f.pos hω hAu hAu hAu
    have re : ((TranslatedInnerProduct φ φ 1).re : ℂ) = TranslatedInnerProduct φ φ 1 := conj_eq_iff_re.1 (by simpa using PI.2.2.1 1)
    exact ⟨_, PI.2.2.2.1.lt_of_ne fun e => hN0 (by rw [← re, ← e]; rfl), re⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℂ → ℂ, A = fun s => A0 M (fun x => (b x : ℂ)) φ (s + (f.n - 1) / 2) := ⟨_, rfl⟩
  have hAd : Differentiable ℂ A := hAdef ▸ hA0d.comp (differentiable_id.add_const _)
  have hAne : A ≠ 0 := fun h => hw₀ (by simpa [hAdef] using congrFun h (w₀ - (f.n - 1) / 2))
  refine ⟨A, fun s => LocalZetaFunction.B0 ∅ M μ b' φ (s + (f.n - 1) / 2), hAd, hAne, ?_⟩
  rintro V T N χ e al aT cz γ ρ₀ rfl hρ₀ tw co hcz
  choose hS hSmp hGs hRep using fun u (hu : u ∈ V) => hall u (Finset.mem_union_left _ hu)
  obtain ⟨c₀, hc₀, hsd⟩ := hside k V μ f φ M hμ hCl hS hSmp
  obtain ⟨Ψ₁, hΨ₁⟩ : ∃ Ψ₁ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, Ψ₁ = fun u => TruncatedTraceCharacter₂ u f.n (ρ u / ‖pv u M.val‖) := ⟨_, rfl⟩
  have htc : ∀ u ∈ V, ∀ e, tc u (μ u) (Ψ₁ u) φ e = c u e * TranslatedInnerProduct φ φ 1 := fun u hu => by
    have := hμ u
    rw [hΨ₁]
    exact tcE s_LocalZetaFunction_St_stR s_LocalZetaFunction_levelIffLocalLevel s_LocalZetaFunction_St_pi u (μ u) f φ M (c u) (ρ u) (hρ u) hCl (hGs u hu) (hS u hu) (hSmp u hu).1 ω hω hAu
  have hq : ∀ u : Pl k, 1 < q u := fun u => by have := (numberFieldPlaces_residueCard_holds k).1 u; linarith
  have hP : ∀ u ∈ V, P u ≠ 0 := fun u hu => by
    have := hμ u
    obtain ⟨e₀, he₀⟩ := (hGs u hu).1
    exact Pne u (hq u) f.n (c u) (P u) (Q u) (hRep u hu) e₀ he₀ (s_LocalZetaFunction_coefficientsNotAllZero k u (μ u) f (c u) φ (hGs u hu) hCl)
  have hFv0 : ∀ u ∈ V, ∃ c₂ : ℝ, 0 < c₂ ∧ LocalMatrixFourierTransform₂ u (μ u) (Ψ₁ u) = fun x => c₂ * IK u (pv u M.val) x := fun u hu => by
    have := hμ u
    obtain ⟨-, c₂, -, hc₂, -, hFb⟩ := (s_LocalZetaFunction_St_loc2 k u f.n (μ u) (pv u M.val) (ρ u) (hρ u) (ht0 u) (hS u hu)).2
    rw [hΨ₁]
    exact ⟨c₂, hc₂, fourier_eq_const_mul_congruenceIndicator u (μ u) _ _ c₂ hFb⟩
  choose! c₂ hc₂ hFv using hFv0
  have hΨTB : ∀ u ∈ V, Ψ₁ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ₁ u) := fun u hu => by
    obtain ⟨hΨT, -, hΨB⟩ := s_LocalZetaFunction_St_ball k u f.n _ (ρ u) (pv u M.val) (ρ u / ‖pv u M.val‖) (hρ u) (hS u hu).le (div_pos (hρ u).pos (htp u))
    rw [PsL_ball_eq_PsR] at hΨT hΨB
    rw [hΨ₁]
    have := (htp u).ne'
    exact ⟨hΨT, hΨB (le_of_eq (by field_simp))⟩
  have hIKT : ∀ u ∈ V, (IK u (pv u M.val) : Mx f.n _ → ℂ) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ u
    exact (congruence_indicator_is_test_function k u f.n (μ u) _ (ht0 u) (hS u hu)).1
  have hbc : Continuous fun x => (b x : ℂ) := Complex.continuous_ofReal.comp hb.1.continuous
  have hVP : V ⊆ V ∪ T := Finset.subset_union_left
  obtain ⟨c₁, d', hc₁, e1, e2, e3, hΦ⟩ := hft D (V ∪ T) μ hD hμ
  simp only [fun Ψ => schwartzBruhat_unit_idele (V ∪ T) Ψ b' d' e1 e2 fun u hu => (e3 u hu).trans (hDS u hu)] at hΦ
  obtain ⟨d, hd⟩ : ∃ d : (Ad k)ˣ, 1 = d := ⟨_, rfl⟩
  rw [hd] at hΦ
  have hdinf : pinf d.val = 1 := by rw [← hd]; exact map_one _
  have hdP : ∀ u ∈ V ∪ T, pv u d.val = 1 := fun u _ => by rw [← hd]; exact map_one _
  have hda : d * aT = aT := by rw [← hd, one_mul]
  have hTs := PsV_mem_TsF V T M N χ Ψ₁ (fun u hu => (hΨTB u hu).1) tw.ts
  obtain ⟨hcont, hcs, hftE⟩ := hΦ _ hTs
  have hTs' : ∀ u ∈ V ∪ T, LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ u
    exact s_LocalZetaFunction_St_fvT k u f.n (μ u) _ (hTs u hu)
  have hcont' := s_LocalZetaFunction_St_sbC k f.n (V ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u)) b' (fun u hu => (hTs' u hu).1) hb'c
  have hI : ∀ σ ≥ (f.n : ℝ) * f.n + 2, Integrable (fun y : G k f.n => AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ Ψ₁) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k f.n => ft (AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ Ψ₁) (fun x => (b x : ℂ))) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    refine ⟨intg local_zeta_function_aux_one s_LocalZetaFunction_St_sbM _ _ _ hTs (bump_decay₂ ε b hb) hcont σ (by linarith), ?_⟩
    have h1 := (integrable_schwartzBruhat_transpose local_zeta_function_aux_one s_LocalZetaFunction_St_sbM _ _ _ hTs' hb'd hcont' σ (by linarith) d hdinf).const_mul (c₁ : ℂ)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hftE]; ring
  obtain ⟨l, hl⟩ := tw.dj.2
  have hlv : l ∉ V := fun h => Finset.disjoint_left.1 tw.dj.1 h hl
  have hlP : l ∈ V ∪ T := Finset.mem_union_right _ hl
  obtain ⟨Z', dZ', hZ'⟩ := s_LocalZetaFunction_St_gzA k f.n (V ∪ T) M g φ χ _ l ((f.n : ℝ) * f.n + 2) f.pos vec tw.ch hcont hcs
    (fun x hx => ⟨schwartzBruhat_eq_zero_of_det_eq_zero V T M N χ _ _ _ l hl hlP hlv x hx, by
      rw [hftE, productFunction_scaled_eq_zero_of_det_eq_zero (V ∪ T) _ b' l hlP d (hdP l hlP) ?_ x hx, mul_zero]
      obtain ⟨a, ha⟩ := tw.sup l hl
      refine ⟨a, fun y hy => ?_⟩
      rw [localTestFunction_of_not_mem _ _ _ _ _ _ hlv, if_pos hl] at hy
      obtain ⟨κ, -, hκ⟩ := ha y hy
      exact ⟨κ, hκ⟩⟩) hI
  obtain ⟨κ, hκ, hR⟩ := s_GammaMultiplicativity_godementJacquetIntegralEulerProduct k f.n μ V T M N χ e e g φ ε b f.pos tw vec hS hb
  have hL := dual_integral_eq_constant_mul d (fun u => c₂ u) f.pos hμ tw co (hda.symm ▸ hcz) vec hS hb'c hb'd hdinf
  rw [hda] at hL
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, 0 < τ ∧ (τ : ℂ) = κ * (c₀ * TranslatedInnerProduct φ φ 1 ^ V.card) := ⟨κ * (c₀ * p ^ V.card), by positivity, by rw [← hpe]; push_cast; rfl⟩
  have hc0 : (c₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₀.ne'
  have hζ : ∀ u ∈ V, ‖e u‖ = 1 := fun u hu => chn tw.ch (tw.atv u hu)
  obtain ⟨σs, hsh⟩ := evV V (fun u s => (Q u).eval (e u * qs u s) ≠ 0 ∧ ∑' i : ℤ, e u ^ i * qe u f.n s i * c u i = (P u).eval (e u * qs u s) / (Q u).eval (e u * qs u s)) fun u hu => by
    obtain ⟨σ, h⟩ := s_LocalZetaFunction_St_shift k u f.n (c u) (P u) (Q u) (e u) (hRep u hu) (hζ u hu)
    exact ⟨σ, fun s hs => ⟨(h s hs).1, (h s hs).2.2.1⟩⟩
  have hn1 : (1 : ℝ) ≤ f.n := by exact_mod_cast f.pos
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have id1 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → ∀ L : ℂ, HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
      (∏ u ∈ V, (Q u).eval (e u * qs u s)) * (Z' (s + (f.n - 1) / 2) / τ) = (∏ u ∈ V, (P u).eval (e u * qs u s)) * A s * L := by
    intro s hs L hLp
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
    have hs1 : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs2 : σs < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
    have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
    have hwn : (f.n : ℝ) ≤ w.re := by nlinarith
    have z1 := (hZ' w hw0).1
    have hint1 : ∀ l ⊆ V, Integrable (fun y : G k f.n => (∏ u ∈ V \ l, Ψ₁ u (gv u y).val) * (AvV l f.n M).indicator (fun _ => (1 : ℂ)) y * AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * exp ((w.re : ℂ) * lnd y)) Measure.haar := by
      intro l hl
      simp only [schwartzBruhat_list_aux (adelic_analysis_basis_statement k) V T l hl M N hS χ Ψ₁ (V ∪ T) hVP]
      have hT2 := PsV_mem_TsF V T M N χ (fun u => if u ∈ l then IK u (pv u M.val) else Ψ₁ u) (fun u hu => by
        by_cases h : u ∈ l
        · simp only [if_pos h]; exact hIKT u hu
        · simp only [if_neg h]; exact (hΨTB u hu).1) tw.ts
      exact intg local_zeta_function_aux_one s_LocalZetaFunction_St_sbM _ _ _ hT2 (bump_decay₂ ε b hb) (hΦ _ hT2).1 w.re (by linarith)
    have h1 := hsd χ e (fun y => AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val)) w tw.ch tw.atv
      ((s_LocalZetaFunction_St_sbC k f.n (V ∪ T) _ _ (isLocallyConstant_localTestFunction V T M N χ _ (fun _ _ => IsLocallyConstant.const 1) tw.ts) hbc).comp contVec).measurable
      (fun u hu y x => (vec_mul_local_invariant adelicAnalysis_aux_three_holds u _ (schwartzBruhat_vanishing_condition u V T M N χ (V ∪ T) hu (hVP hu) _) y x).1) hwn Ψ₁ hΨTB hint1
    have hws : w - (f.n - 1) / 2 = s := by rw [hw]; ring
    rw [hws, hR s w L hs1 hw hLp] at h1
    simp only [schwartzBruhat_localTestFunction_eq_prod_mul V T M N χ Ψ₁ (V ∪ T) hVP, localMatrix_vec_eq] at z1
    rw [h1] at z1
    have hQ0 : ∏ u ∈ V, (Q u).eval (e u * qs u s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (hsh s hs2 u hu).1
    have hsum2 : ∏ u ∈ V, ∑' i : ℤ, e u ^ i * qe u f.n s i * tc u (μ u) (Ψ₁ u) φ i = (∏ u ∈ V, (P u).eval (e u * qs u s)) / (∏ u ∈ V, (Q u).eval (e u * qs u s)) * TranslatedInnerProduct φ φ 1 ^ V.card := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [← (hsh s hs2 u hu).2, ← tsum_mul_right]
      congr 1; funext e; rw [htc u hu]; ring
    rw [hsum2] at z1
    rw [← hw, z1, hAdef, hτe]
    simp only [← hw]
    field_simp
  have id2 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → ∀ L' : ℂ, HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      Z' (1 - s + (f.n - 1) / 2) / τ = (c₁ * Real.exp ((f.n - 1) / 2 * (f.n * ln aT)) * (ρ₀ * ∏ u ∈ V, c₂ u) / τ : ℝ) * (conj (cz * χ aT ^ f.n) * γ) * exp ((f.n * ln aT : ℝ) * s) * LocalZetaFunction.B0 ∅ M μ b' φ (s + (f.n - 1) / 2) * L' := by
    intro s hs L' hLp'
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
    have hs1 : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
    have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
    have z2 := (hZ' w hw0).2
    have e0 : (1 : ℂ) - s + (f.n - 1) / 2 = f.n - w := by rw [hw]; ring
    have h1 := hL s w L' hs1 hw hLp'
    rw [show GeneralLinearForms.Proofs₂.GodementJacquetLeftSide.DualLocalTestFunction V T M N χ μ (fun u => c₂ u) = _ from localFourier_localTestFunction V T M N χ Ψ₁ μ (fun u => c₂ u) hFv] at h1
    rw [e0, z2, ← hw]
    simp only [hftE]
    have e1 : ∀ y : G k f.n, (c₁ : ℂ) * AdelicProductTestFunction (V ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
        = (c₁ : ℂ) * (AdelicProductTestFunction (V ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) := fun y => by ring
    simp only [e1]
    rw [integral_const_mul, h1]
    push_cast; ring
  have he1 : ∀ u ∉ V ∪ T, ‖e u‖ = 1 := fun u hu => chn tw.ch (tw.un u hu)
  have h2 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → 2 < s.re := fun s hs => by
    have := lt_of_le_of_lt (le_max_left _ _) hs
    nlinarith
  have dZ : Differentiable ℂ fun s => Z' (s + (f.n - 1) / 2) / τ := (dZ'.comp (differentiable_id.add_const _)).div_const _
  have hZne : (fun s => Z' (s + (f.n - 1) / 2) / τ) ≠ 0 := by
    intro h
    obtain ⟨s, hs, hPs, hAs⟩ := nzV V (fun u _ => hq u) A hAd hAne P hP e hζ (max ((f.n : ℝ) * f.n + 2) σs)
    obtain ⟨L, hL0, hLp⟩ := (exists_hasProd_inv_eulerFactor_ne_zero s_RankinSelbergIntegrals_St_log s_LocalZetaFunction_St_unit f.pos vec e he1 s (h2 s hs)).1
    have h3 := id1 s hs L hLp
    rw [show Z' (s + (f.n - 1) / 2) / τ = 0 from congrFun h s, mul_zero] at h3
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 hPs) hAs) hL0 h3.symm
  refine ⟨_, _, max ((f.n : ℝ) * f.n + 2) σs, dZ, hZne, div_pos (mul_pos (mul_pos hc₁ (Real.exp_pos ((f.n - 1) / 2 * (f.n * ln aT)))) (mul_pos hρ₀ (Finset.prod_pos hc₂))) hτ, fun s hs => ?_⟩
  obtain ⟨⟨L, h3, h4⟩, L', h5, h6⟩ := exists_hasProd_inv_eulerFactor_ne_zero s_RankinSelbergIntegrals_St_log s_LocalZetaFunction_St_unit f.pos vec e he1 s (h2 s hs)
  exact ⟨L, L', h3, h5, h4, h6, id1 s hs L h4, id2 s hs L' h6⟩

end GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
