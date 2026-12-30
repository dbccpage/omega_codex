import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.StepStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Link.Y
open GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.SelbergMembership_one GeneralLinearForms.Main.Top
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership
open G hiding lam shift core
variable {k : Type} [Field k] [NumberField k]

def EqAt (μ : Multiset ℂ) (m : ℕ) (G : ℂ → ℂ) : Prop := ∃ (N : ℝ) (ε : ℂ), 0 < N ∧ (∀ x ∈ μ, 0 ≤ x.re) ∧
  ∀ s : ℂ, (N : ℂ) ^ (s / 2) * G s * (-s) ^ m * conj (ig μ (1 - conj s)) = ε * (N : ℂ) ^ ((1 - s) / 2) * conj (G (1 - conj s)) * (s - 1) ^ m * ig μ s

theorem pure (H P Q EL ER E : ℂ → ℂ) (μ : Multiset ℂ) (c c₁ C : ℂ) (α b u : ℝ) (m : ℕ) (hH : Differentiable ℂ H) (hQ : Differentiable ℂ Q) (hL : Differentiable ℂ EL) (hE : Differentiable ℂ E)
    (Q0 : Q ≠ 0) (L0 : EL ≠ 0) (E0 : ∀ s : ℂ, 0 < s.re → E s ≠ 0) (hμ : ∀ x ∈ μ, 0 ≤ x.re) (hc : c ≠ 0) (hC : C ≠ 0) (fe : FunctionalEquationLevel.StandardFunctionalEquationIdentity H u m P Q EL ER c₁ b)
    (hP : ∀ s, P s * E s = C * exp (-(α * s)) * Q s * st E s) (hg : ∀ s, ER s * ig μ s = c * EL s * conj (ig μ (1 - conj s))) (hm : m = 0 ∨ (u = 0 ∧ ∀ s, E s = 1)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s, G s * E s = H s) ∧ EqAt μ m G := by
  have dI := invGammaProd_differentiable μ
  have dI' := st_diff dI
  have dE' := st_diff hE
  have dH' := st_diff hH
  have e1 : ∀ s, H s * (C * c * exp (-(α * s)) * st E s * st (ig μ) s * (-s) ^ m) = c₁ * exp (b * (1 - s)) * st H s * ig μ s * (s - 1) ^ m * E s := by
    refine entire_mul_right_cancel (D := fun s => Q s * EL s) (by fun_prop) (by fun_prop) (hQ.mul hL) (mul_ne_zero_of_differentiable hQ hL Q0 L0) fun s => ?_
    have h1 := fe s
    have p1 : ((u : ℂ) * I - s) ^ m = (-s) ^ m := by rcases hm with rfl | ⟨rfl, -⟩ <;> simp
    have p2 : (s - 1 - (u : ℂ) * I) ^ m = (s - 1) ^ m := by rcases hm with rfl | ⟨rfl, -⟩ <;> simp
    rw [p1, p2, map_sub, map_one] at h1
    have h2 := hP s
    have h3 := hg s
    simp only [st] at h2 ⊢
    linear_combination (E s * ig μ s) * h1 - (H s * (-s) ^ m * ER s * ig μ s) * h2 - (H s * (-s) ^ m * C * exp (-(α * s)) * Q s * conj (E (1 - conj s))) * h3
  obtain ⟨G, hG, hGE⟩ : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, G s * E s = H s := by
    rcases hm with rfl | ⟨-, h1⟩
    · refine quo H E _ _ hH hE (by fun_prop) (by fun_prop) E0 (fun s hs => ?_) e1
      have := st_ne E0 s hs
      have := st_ne (invGammaProd_ne_zero_of_re_pos μ hμ) s hs
      simp [*]
    · exact ⟨H, hH, fun s => by rw [h1, mul_one]⟩
  have dG' := st_diff hG
  have ne1 : E ≠ 0 := fun h => E0 1 (by simp) (congrFun h 1)
  have ne2 : st E ≠ 0 := fun h => st_ne E0 0 (by simp) (congrFun h 0)
  have e2 : ∀ s, G s * (C * c * exp (-(α * s)) * st (ig μ) s * (-s) ^ m) = c₁ * exp (b * (1 - s)) * st G s * ig μ s * (s - 1) ^ m := by
    refine entire_mul_right_cancel (D := fun s => E s * st E s) (by fun_prop) (by fun_prop) (hE.mul dE') (mul_ne_zero_of_differentiable hE dE' ne1 ne2) fun s => ?_
    have h1 := e1 s
    have h2 : st H s = st G s * st E s := by simp only [st]; rw [← hGE, map_mul]
    rw [h2, ← hGE s] at h1
    linear_combination h1
  refine ⟨G, hG, hGE, Real.exp (b - α), c₁ / (C * c) * exp ((b + α) / 2), Real.exp_pos _, hμ, fun s => ?_⟩
  have hN : ∀ w : ℂ, ((Real.exp (b - α) : ℝ) : ℂ) ^ w = exp ((b - α) * w) := fun w => by
    rw [Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]; push_cast; rfl
  have h1 := e2 s
  simp only [st] at h1
  rw [hN, hN]
  have x1 : exp (((b : ℂ) + α) / 2) * exp ((b - α) * ((1 - s) / 2)) * exp (-(α * s)) = exp (b * (1 - s)) * exp ((b - α) * (s / 2)) := by
    simp only [← Complex.exp_add]; congr 1; ring
  have x0 := Complex.exp_ne_zero (-((α : ℂ) * s))
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hC hc) x0) ?_
  have y : C * c * (c₁ / (C * c)) = c₁ := by field_simp
  generalize c₁ / (C * c) = e at y ⊢
  subst y
  linear_combination exp ((b - α) * (s / 2)) * h1 - C * c * e * conj (G (1 - conj s)) * (s - 1) ^ m * ig μ s * x1

section
variable {S : Finset (Pl k)} {d : ℕ} {T : Multiset ℝ} {L L' H : ℂ → ℂ} {μ : Multiset ℂ}

theorem CompletesAt.congr (h : CompletesAt μ d S T L) (e : ∀ s : ℂ, 2 < s.re → L s = L' s) : CompletesAt μ d S T L' := by
  obtain ⟨β, N, ε, Λ, h1, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨β, N, ε, Λ, h1, h3, h4, h5, h6, h7, h8, fun s hs => e s hs ▸ h9 s hs⟩

theorem lam {β : Sys k} {G : ℂ → ℂ} {m : ℕ} (hβ : ∀ v ∈ S, (β v).card ≤ d ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) (dG : Differentiable ℂ G) (e : ∀ s, G s * ∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s) = H s)
    (fe : EqAt μ m G) (h0 : ∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) : CompletesAt μ d S (Multiset.replicate m 0) fun s => H s / (s - 1) ^ m := by
  obtain ⟨N, ε, hN, m0, fe⟩ := fe
  have dI := invGammaProd_differentiable μ
  have dA : Differentiable ℂ fun s => (N : ℂ) ^ (s / 2) * G s * s ^ m := ((pow_diff hN).mul dG).mul (differentiable_pow m)
  have a1 : ∀ s, (N : ℂ) ^ (s / 2) * G s * s ^ m * st (ig μ) s = ε * st (fun s => (N : ℂ) ^ (s / 2) * G s * s ^ m) s * ig μ s := fun s => by
    have c : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = (N : ℂ) ^ ((1 - s) / 2) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hN.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 hN.ne'), ← ofReal_log hN.le, ← exp_conj]
      simp only [map_mul, conj_ofReal, map_div₀, map_sub, map_one, conj_conj, map_ofNat]
    have x : s ^ m = (-1) ^ m * (-s) ^ m := by rw [← mul_pow]; ring
    have y : (1 - s) ^ m = (-1) ^ m * (s - 1) ^ m := by rw [← mul_pow]; ring
    simp only [st, map_mul, map_pow, map_sub, map_one, conj_conj, c]
    rw [x, y]
    linear_combination (-1) ^ m * fe s
  obtain ⟨Λ, dΛ, hΛ⟩ := quo _ (ig μ) _ _ dA dI ((st_diff dA).const_mul ε) (st_diff dI) (invGammaProd_ne_zero_of_re_pos μ m0) (st_ne (invGammaProd_ne_zero_of_re_pos μ m0)) a1
  have f : ∀ s, Λ s = ε * st Λ s := entire_mul_right_cancel dΛ ((st_diff dΛ).const_mul ε) (dI.mul (st_diff dI))
    (fun z => mul_ne_zero (invGammaProd_ne_zero_of_re_pos μ m0 (1 / 2) (by simp)) (st_ne (invGammaProd_ne_zero_of_re_pos μ m0) (1 / 2) (by simp; norm_num)) (congrFun z _)) fun s => by
      have := a1 s
      simp only [← hΛ, st, map_mul, Pi.mul_apply] at this ⊢
      linear_combination this
  have l : ∀ s, Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * s ^ m * H s := fun s => by
    rw [← e s, loc, ← ig]
    linear_combination (∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s)) * hΛ s
  have n : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0 := fun s hs z => mul_ne_zero (mul_ne_zero (pow_ne hN _) (pow_ne_zero m fun x : s = 0 => by rw [x] at hs; norm_num at hs)) (h0 s hs) (by rw [← l, z, zero_mul])
  refine ⟨β, N, ε, Λ, hβ, m0, hN, ?_, dΛ, f, half f n, fun s hs => ?_⟩
  · have x := congrArg norm (f 1)
    have y := congrArg norm (f 0)
    have z := norm_pos_iff.2 (n 1 (by norm_num))
    simp only [st, norm_mul, norm_conj, map_one, map_zero, sub_self, sub_zero] at x y
    rw [y, ← mul_assoc] at x
    have := mul_right_cancel₀ z.ne' ((one_mul _).trans x)
    nlinarith [norm_nonneg ε]
  · have : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun x => by rw [x] at hs; norm_num at hs)
    rw [l]
    simp only [Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero, mul_pow]
    field_simp

theorem shift (u : ℝ) (h : CompletesAt μ 1 (∅ : Finset (Pl k)) {0} L) : CompletesAt (μ.map (· - u * I)) 1 S {u} fun s => L (s - u * I) * ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s) := by
  obtain ⟨β, N, ε, Λ, -, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have c := pow_ne h4 (u * I / 2)
  refine ⟨fun v => {qs v (-(u * I))}, N, ε * ((N : ℂ) ^ (u * I / 2) / conj ((N : ℂ) ^ (u * I / 2))), fun s => (N : ℂ) ^ (u * I / 2) * Λ (s - u * I),
    fun v _ => ⟨by simp, fun z hz => ?_⟩, fun m hm => ?_, h4, by simp [h5, h4.ne'], by fun_prop, fun s => ?_, fun s z => ?_, fun s hs => ?_⟩
  · rw [Multiset.mem_singleton.1 hz, qs, norm_cpow_eq_rpow_re_of_pos (by linarith [(numberFieldPlaces_residueCard_holds k).1 v])]
    simp
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hm
    simpa using h3 x hx
  · have := (map_ne_zero conj).2 c
    simp only [map_mul]
    rw [h7, show 1 - conj (s - u * I) = 1 - conj s - u * I by simp; ring]
    field_simp
  · simpa using h8 _ ((mul_eq_zero.1 z).resolve_left c)
  · have := h9 (s - u * I) (by simpa using hs)
    have p : (N : ℂ) ^ (s / 2) = (N : ℂ) ^ (u * I / 2) * (N : ℂ) ^ ((s - u * I) / 2) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.2 h4.ne')]; congr 1; ring
    have g : ∀ m : ℂ, s + (m - u * I) = s - u * I + m := fun m => by ring
    simp only [loc, Finset.prod_empty, Multiset.map_map, Function.comp, g, p, Multiset.map_singleton, Multiset.prod_singleton, ofReal_zero] at this ⊢
    linear_combination ((N : ℂ) ^ (u * I / 2) * ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s)) * this

end

open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters in
theorem core (rat : St_rat) [IsTotallyReal k] [AdeleTopologyProperties k] [Unique (k →+* ℂ)] (f : Form k) (S : Finset (Pl k)) (a : Sys k) (hPar : Par f S a) (hr : ∀ v z, Ray v f z → ht v z ≤ 0)
    (hI : ∀ τ, ∃ (g : Form k) (l : Multiset ℂ), Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l ∧ ∀ z ∈ l, HasHalfIntegerRealPart z) (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (hHd : Differentiable ℂ H)
    (hPF : PairGroupings.IsZeroFreePairContinuation S a one H u m) (hm : m = 0 ∨ (u = 0 ∧ S = ∅)) : ∃ (β : Sys k) (G : ℂ → ℂ) (ν : Multiset ℂ), (∀ v ∈ S, (β v).card ≤ f.n ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) ∧ Differentiable ℂ G ∧
      (∀ s, G s * ∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s) = H s) ∧ EqAt ν m G ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → Artin.Match l ν := by
  obtain ⟨μ, hμ⟩ := s_ArchimedeanParameters_St_sd.1
  obtain ⟨A, hA⟩ := s_ArchimedeanParameters_St_arR k
  obtain ⟨B, hB⟩ := functional_equation_level_holds k μ A hμ
  have hq := (numberFieldPlaces_residueCard_holds k).1
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := s_ArchimedeanParameters_St_cs k f S a hPar
  obtain ⟨L, hL, -⟩ := archimedean_models_model_statement k ℝ μ (k →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hEig : Eigen f := (S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => ⟨a v, hPar v (by simpa using hv)⟩
  choose μ' hμ' using fun v : Pl k => (s_GodementJacquet_St_lcF k v).2.1
  choose c P Q β C j hG hR hP hβ hray hC hE using fun v => @s_SelbergMembership_St_loc k _ _ _ v (μ' v) (hμ' v) f hEig
  obtain ⟨-, c₁, b, -, hFE⟩ := hB f S a L μ' c P Q H u m hPar hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) hHd hPF
  obtain ⟨κ, β₀, hκ, hgm⟩ := s_FunctionalEquationLevel_St_gam k μ A f S a L hμ hPar hL
  obtain ⟨ν, c₀, hν, hν0, hc₀, hg⟩ := s_SelbergMembership_St_gam (∑ i, (L i : Multiset CharacterEntry)) κ β₀ hκ (by
      intro x hx
      obtain ⟨τ, -, hx⟩ := Multiset.mem_sum.1 hx
      obtain ⟨g, l, h1, h2, h4⟩ := hI τ
      refine h4 _ ?_
      rw [hzL numberFieldPlaces_residueCard_holds satake_uniqueness s_ArchimedeanParameters_St_infU μ A f g L hμ (fun n τ e => (hA n τ).2 e) hL h1 τ l h2]
      exact Multiset.mem_map_of_mem _ hx)
    (by rw [EL_sum_eq_prod, ER_sum_eq_prod]; exact hgm) (analyticOrderAt_gamma_factor_le numberFieldPlaces_residueCard_holds number_field_places_third_quadratic_statement s_RankinSelbergIntegrals_St_ok0 gamma_factors_entire_gaussian_decay s_WhittakerExponentBound_characterValuesInfinite godement_jacquet_ramified_twist every_place_dirichlet_statement s_PairGroupings_St_pf0 μ A f S a L hμ hPar hL)
  have hM : ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → Artin.Match l ν := fun τ l h => by
    rw [hzL numberFieldPlaces_residueCard_holds satake_uniqueness s_ArchimedeanParameters_St_infU μ A f f L hμ (fun n τ e => (hA n τ).2 e) hL (hEig.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩) τ l h,
      Subsingleton.elim τ default]
    simpa using rat _ ν c₀ hc₀ hν hg
  rw [← EL_sum_eq_prod, ← ER_sum_eq_prod] at hFE
  have hb1 : ∀ v ∈ S, ∀ z ∈ β v, ‖z‖ ≤ 1 := fun v hv z h => ht_le v (hq v) z (hr v z (hray v z h))
  have E0 : ∀ s : ℂ, 0 < s.re → ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun v hv => by
    unfold LevelFunctionalEquation₃.pq; rw [eval_ep_eq_eul]; exact eul_ne v (hq v) _ (hb1 v hv) s hs
  obtain ⟨G, dG, hGE, hEq⟩ := Y.pure H _ _ _ _ (fun s => ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s) ν c₀ c₁ (∏ v ∈ S, C v) (∑ v ∈ S, j v * Real.log (q v)) b u m hHd (FunctionalEquationGrowth.differentiable_prod_eval_cpow hq S Q) (gamma_factors_entire_gaussian_decay ℝ _).1
    (LevelFunctionalEquation₃.prod_diff S _ fun v => LevelFunctionalEquation₃.differentiable_polynomial_cpow _ (hq v) _) (FunctionalEquationGrowth.prod_eval_cpow_ne_zero hq S Q fun v _ => (hR v).1)
    (by rw [EL_sum_eq_prod]; exact (FunctionalEquationGrowth.far_ne s_EisensteinSums_realGammaFactorsNoZerosFar fun i => (L i : Multiset CharacterEntry)).1) E0 hν0 hc₀ (Finset.prod_ne_zero_iff.2 fun v _ => hC v) hFE (by
      intro s
      have x : exp (-(((∑ v ∈ S, j v * Real.log (q v) : ℝ) : ℂ) * s)) = ∏ v ∈ S, qs v s ^ j v := by
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Complex.exp_sum]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_int_mul]; congr 1; ring
      rw [x]
      simp only [FunctionalEquationLevel.pe, st, LevelFunctionalEquation₃.pq, eval_ep_eq_eul, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have := hE v (qs v s) (by rw [qs_eq_exp_neg_log_mul v (hq v)]; exact Complex.exp_ne_zero _)
      rw [conj_one_div_q_mul_qs v (hq v)] at this
      exact this) hg (hm.imp id fun h => ⟨h.1, fun s => by simp [h.2]⟩)
  exact ⟨β, G, ν, fun v hv => ⟨hβ v, hb1 v hv⟩, dG, fun s => by simpa only [LevelFunctionalEquation₃.pq, eval_ep_eq_eul, qs] using hGE s, hEq, hM⟩

theorem match_sub {l μ : Multiset ℂ} (h : Artin.Match l μ) (u : ℝ) : Artin.Match (l.map (· + ((-u : ℝ) : ℂ) * I)) (μ.map (· - u * I)) := by
  have := congrArg (Multiset.map (· + u * I)) h
  simp only [Artin.Match, Multiset.map_add, Multiset.map_map, Function.comp] at this ⊢
  convert this using 3 <;> first | ring1 | (simp; ring1)

theorem s_mu : St_mu := fun rat eQ cr f S a τ l hf hl => by
  have := s_Ra_adelesLocallyCompact ℚ
  have : Unique (ℚ →+* ℂ) := ⟨⟨τ⟩, fun _ => Subsingleton.elim _ _⟩
  have key : ∀ (f : Form ℚ) S a H u m, Par f S a → Differentiable ℂ H → PairGroupings.IsZeroFreePairContinuation S a one H u m → m = 0 ∨ u = 0 ∧ S = ∅ → (∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) →
      ∃ μ, (∀ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → Artin.Match l μ) ∧ CompletesAt μ f.n S (Multiset.replicate m 0) fun s => H s / (s - 1) ^ m := fun f S a H u m hf dH pf hm nz => by
    have t : f.IsTemperedAtAlmostAllPlaces := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv, ur eQ f v _ (hf v hv)⟩
    obtain ⟨β, G, ν, h1, h2, h3, h4, h5⟩ := core rat f S a hf (fun v z hz => t1 eQ v _ 0 z (t.mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hz) (tI eQ _ t) H u m dH pf hm
    exact ⟨ν, h5 τ, lam h1 h2 h3 h4 nz⟩
  obtain ⟨H, u, m, dH, pf, eu, rfl | ⟨rfl, hn, ha⟩, -⟩ := std hf
  · obtain ⟨μ, h1, h2⟩ := key f S a H u 0 hf dH pf (.inl rfl) (Link.H.nz dH pf eu (cr f S a hf))
    exact ⟨μ, _, _, h1 l hl, eu, h2.congr fun s _ => by simp [pol]⟩
  obtain ⟨o', ho, hs, -⟩ := s_GammaMultiplicativity_St_triv ℚ
  obtain ⟨o, on, -, os, oi⟩ := s_ExactTransfers_St_rep ℚ o'
  obtain ⟨l₀, h₀⟩ := (oi τ).1
  have hP : Par o ∅ one := fun v _ => os v _ (hs v)
  obtain ⟨H', u', m', dH', pf', eu', -, -⟩ := std hP
  obtain ⟨rfl, rfl⟩ := pf'.2.1.2 fun v _ => by simp [one]
  obtain ⟨μ, z0, z⟩ := key o ∅ one H' 0 1 hP dH' pf' (.inr ⟨rfl, rfl⟩) (Link.H.nz dH' pf' eu' (cr _ _ _ hP))
  rw [on, ho] at z
  obtain ⟨g, -, gs, gi⟩ := s_NormTwist_St_twInf ℚ o ∅ one (-u) hP
  obtain rfl := s_ExactTransfers_St_inU ℚ f g τ _ _ (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv, by
    simpa [ha v hv, tw, one] using gs v (by simp)⟩) hl (gi τ _ h₀)
  refine ⟨_, _, _, match_sub (z0 _ h₀) u, eu, hn ▸ (shift u z).congr fun s hs => ?_⟩
  have e : ∀ v : Pl ℚ, eulerFactorPolynomial (one v) (qs v (s - u * I)) = eulerFactorPolynomial {qs v (-(u * I))} (qs v s) := fun v => by simp [one, eulerFactorPolynomial, sub_eq_add_neg s, residueCardPow_add₃, mul_comm]
  have p := eu' (s - u * I) (by simpa using hs)
  have p' := less (g := fun v => (eulerFactorPolynomial {qs v (-(u * I))} (qs v s))⁻¹) (Finset.empty_subset S) (L := H s / pol (Multiset.replicate 1 u) s) (by
    convert eu s hs using 4 with v; exact (ha _ v.2).symm)
  simp only [e] at p
  have n : ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s) ≠ 0 := by
    simp only [← e]
    exact prod_eulerFactor_ne_zero (by simp [one]) (by simp; linarith)
  have := p.unique p'
  rw [Finset.sdiff_empty, Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ n] at this
  rw [← this]
  simp [pol]

end GeneralLinearForms.Link.Y
