import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.Loc GeneralLinearForms.Proofs₂
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence IR TruncatedCornerCharacter)
open GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor GeneralLinearForms.Proofs₂.LocalLevelPolarisation
namespace Level
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem qe_eq_residueCardCpow_zpow_mul (n : ℕ) (s : ℂ) (e : ℤ) : qe v n s e = qs v s ^ e * qe v n 0 e := by
  rw [residueCpow_eq_exp, ← exp_int_mul, qe, qe, ← Complex.exp_add]; congr 1; ring

theorem poly {n N : ℕ} {t : ℤ → ℂ} {P Q : ℂ[X]} {A : Multiset ℂ} {e₁ : ℤ} (h : Rep v n t P Q) (lo : ∀ e < -(N : ℤ), t e = 0)
    (hi : ∀ e > e₁, ∑ i ∈ Finset.range (A.card + 1), (eulerPolynomial₃ A).coeff i * qe v n 0 (-(i : ℤ)) * t (e - i) = 0) :
    ∃ p : ℂ[X], Rep v n t p (eulerPolynomial₃ A * X ^ N) ∧ (t (-N) ≠ 0 → p.eval 0 ≠ 0) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℂ, ∀ e, a e = ∑ i ∈ Finset.range (A.card + 1), (eulerPolynomial₃ A).coeff i * qe v n 0 (-(i : ℤ)) * t (e - i) := ⟨_, fun _ => rfl⟩
  obtain ⟨hQ, σ, hs⟩ := h
  obtain ⟨τ, hτ⟩ := far v hQ
  refine ⟨∑ r ∈ Finset.range ((e₁ + N).toNat + 1), C (qe v n 0 (r - N) * a (r - N)) * X ^ r,
    ⟨mul_ne_zero (eulerPolynomial_ne_zero₃ A) (pow_ne_zero _ X_ne_zero), max σ τ, fun s hσ => ?_⟩, fun h0 => ?_⟩
  · have n0 := hτ s (max_lt_iff.1 hσ).2
    have x0 := residueCpow_ne_zero (v := v) s
    obtain ⟨Z, h0⟩ : Summable fun e => qe v n s e * t e := (summable_mul_left_iff n0).1 (hs s (max_lt_iff.1 hσ).1).summable
    have h1 : HasSum (fun e => qe v n s e * a e) ((eulerPolynomial₃ A).eval (qs v s) * Z) := by
      have := hasSum_sum (s := Finset.range (A.card + 1)) fun i _ => ((Equiv.subRight (i : ℤ)).hasSum_iff.2 h0).mul_left ((eulerPolynomial₃ A).coeff i * qs v s ^ i)
      rw [← Finset.sum_mul, ← eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerPolynomial_le A))] at this
      convert this using 2 with e
      rw [ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : qe v n s e = qe v n s i * qe v n s (e - i) := by rw [← residueCardExp_add]; congr 1; ring
      rw [this, residueCardCpow_pow_eq v (one_pos.trans (q1 v)) n s i]
      simp only [Function.comp, Equiv.subRight_apply]
      ring
    have h2 : HasSum (fun e => qe v n s e * a e) (∑ e ∈ (Finset.range ((e₁ + N).toNat + 1)).image fun r : ℕ => (r : ℤ) - N, qe v n s e * a e) :=
      hasSum_sum_of_ne_finset_zero fun e he => by
        by_cases l : e < -(N : ℤ)
        · rw [ha, Finset.sum_eq_zero fun i _ => by rw [lo _ (by omega), mul_zero], mul_zero]
        · rw [ha, hi e (not_le.1 fun l' => he (Finset.mem_image.2 ⟨(e + N).toNat, Finset.mem_range.2 (by omega), by omega⟩)), mul_zero]
    convert h0.mul_left ((eulerPolynomial₃ A * X ^ N).eval (qs v s)) using 1
    rw [eval_mul, mul_right_comm, h1.unique h2, Finset.sum_image fun _ _ _ _ e => by simpa using e, eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [qe_eq_residueCardCpow_zpow_mul n s, zpow_sub₀ x0]
    simp only [eval_mul, eval_C, eval_pow, eval_X, zpow_natCast]
    field_simp
  · have : a (-N) = t (-N) := by
      rw [ha, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by rw [lo _ (by omega), mul_zero], coeff_zero_eq_eval_zero, eulerPolynomial_eval_zero]
      simp [qe]
    rw [eval_finsetSum, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by simp]
    simp [this, h0, qe]

theorem order {p p' Pg Qg : ℂ[X]} {β : Multiset ℂ} {c c' : ℂ} {N : ℕ} {J : ℤ} (hQ : Qg ≠ 0) (hc' : c' ≠ 0) (h0 : p'.eval 0 ≠ 0)
    (g : ∀ x ≠ 0, Pg.eval x * eulerFactorPolynomial β x = c' * x ^ J * Qg.eval x * eul' v β x)
    (e : ∀ x : ℂ, x ≠ 0 → c * p.eval x * Qg.eval x * conj ((eulerPolynomial₃ β * X ^ 0).eval (conj (1 / (q v * x)))) = Pg.eval x * (eulerPolynomial₃ β * X ^ N).eval x * conj (p'.eval (conj (1 / (q v * x))))) :
    0 ≤ J + N := by
  by_contra h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, J + N + (k + 1 : ℕ) = 0 := ⟨(-(J + N) - 1).toNat, by omega⟩
  have l : Tendsto (fun x : ℂ => c' * conj (p'.eval (conj (1 / (q v * x))))) (Bornology.cobounded ℂ) (𝓝 (c' * conj (p'.eval 0))) := by
    have : Continuous fun y : ℂ => c' * conj (p'.eval (conj (y * (q v : ℂ)⁻¹))) := by fun_prop
    simpa [Function.comp_def] using (this.tendsto 0).comp (tendsto_inv₀_cobounded (α := ℂ))
  replace l : Tendsto (fun x => (C c * p * X ^ (k + 1)).eval x) (Bornology.cobounded ℂ) (𝓝 (c' * conj (p'.eval 0))) := l.congr' (by
    filter_upwards [(eul_lim (β.map conj) (q v : ℂ)⁻¹).eventually_ne one_ne_zero, Bornology.eventually_ne_cobounded 0, Bornology.le_cofinite ℂ (eventually_eval_ne_zero_cofinite hQ)] with x h1 h2 h3
    rw [← eul'_eq] at h1
    have o : x ^ J * x ^ N * x ^ (k + 1) = 1 := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h2, ← zpow_add₀ h2, hk, zpow_zero]
    have e := e x h2
    simp only [pow_zero, mul_one, eval_mul, eval_pow, eval_X, eval_C, ← eul_eval] at e ⊢
    rw [← eul'] at e
    refine mul_left_cancel₀ (mul_ne_zero h3 h1) ?_
    linear_combination -x ^ (k + 1) * e - x ^ N * x ^ (k + 1) * conj (p'.eval (conj (1 / (q v * x)))) * g x h2
      - c' * Qg.eval x * eul' v β x * conj (p'.eval (conj (1 / (q v * x)))) * o)
  by_cases d : 0 < (C c * p * X ^ (k + 1)).degree
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_atTop _ d tendsto_norm_cobounded_atTop) _ l.norm
  · rw [eq_C_of_degree_le_zero (not_lt.1 d), coeff_zero_eq_eval_zero] at l
    simp [hc', h0] at l

variable [AdeleTopologyProperties K] {μ : Measure (v.adicCompletion K)} [μ.IsAddHaarMeasure] {f : Form K}

theorem series {o} {A : Multiset ℂ} (ho : HasRationalZetaIntegral v f o) (hA : ∀ z ≠ 0, o z ≤ A.count z) {ψ M} (hψ : InCuspidalClass f ψ) (l : Lev {v} M ψ) {Ψ} (hΨ : Ψ ∈ TsF (v.adicCompletion K) f.n) {N : ℕ}
    (lo : ∀ e < -(N : ℤ), LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ = 0) : ∃ p : ℂ[X], Rep v f.n (tc v μ Ψ ψ) p (eulerPolynomial₃ A * X ^ N) ∧ (tc v μ Ψ ψ (-N) ≠ 0 → p.eval 0 ≠ 0) := by
  obtain ⟨P, Q, hR, -⟩ := s_LocalZetaFunction_matrixCoefficientSeriesRational K v μ f ψ hψ Ψ hΨ
  obtain ⟨e₁, h⟩ := s_LocalZetaFunction_St_o2s K v μ f o A ho hA ψ hψ Ψ hΨ
  obtain ⟨ω, hω, au⟩ := s_LocalZetaFunction_St_cau K f ψ {v} hψ
  have s := LocalLevelBoundSimpleVector.self_mem_translateSpan₃ {v} ψ
  refine poly (e₁ := e₁) hR (fun e he => by rw [tc, lo e he, pairing_zero_left₂]) fun e he => ?_
  refine Eq.trans ?_ (pairing_zero_left₂ ψ)
  rw [← h e he, TA, piSum s_LocalZetaFunction_St_pi f.pos ω hω _ au ψ s _ _ _ fun i : ℕ =>
    (opLin s_LocalZetaFunction_truncatedOperatorFiniteSum s_LocalZetaFunction_levelIffLocalLevel v _ μ M ψ Ψ hΨ _).1 ψ ⟨s, l⟩]
  rfl

theorem vector {φ Φ M} (hφ : InCuspidalClass f φ) (hΦ : InCuspidalClass f Φ) (l : Lev {v} M Φ) (hM : ‖pv v M.val‖ ≤ 1) {Ψ} (hΨ : Ψ ∈ TsF (v.adicCompletion K) f.n) (b : IsCongruenceBiInvariant v (pv v M.val) Ψ) {e : ℤ}
    (h : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) Φ ≠ 0) : ∃ ψ ∈ LevelPartOfTranslateSpan v M φ, tc v μ Ψ ψ e ≠ 0 := by
  by_contra! z
  have lj := s_LocalZetaFunction_levelIffLocalLevel K v f.n M
  obtain ⟨ν, -, hν⟩ := s_LocalZetaFunction_truncatedOperatorFiniteSum K v f.n μ _ e (M.isUnit.map (pv v)).ne_zero Ψ hΨ
  have ac : ∀ F, Lev {v} M F → act (ν.mapDomain (finitePlaceEmbedding v)) F = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) F := fun F hF => _root_.funext fun g => by
    rw [hν _ _ F ((lj F).1 hF), act, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  obtain ⟨ω, hω, au⟩ := s_LocalZetaFunction_St_cau K f φ {v} hφ
  refine h (ac Φ l ▸ s_LocalLevelBound_St_adm K v f φ Φ M _ hφ hΦ (fun y hy => ?_) (fun x hx => ?_) l)
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact RecurrencesAndSeparation_Lib_co.on_jFin (adelicAnalysis_aux_three_holds K _) v y
  have hy : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x ∈ LevelPartOfTranslateSpan v M φ := ⟨(opLin s_LocalZetaFunction_truncatedOperatorFiniteSum s_LocalZetaFunction_levelIffLocalLevel v _ μ M φ Ψ hΨ _).1 x hx,
    (lj _).2 (s_LocalZetaFunction_integralOperatorLevel K v _ μ _ _ _ x _ hM fun κ hκ y => by
      rw [restrictToDetValuation, restrictToDetValuation, Equiv.apply_symm_apply, det_mul, map_mul, LocalZetaSesquilinearForm.valued_det_of_mem_maximalCompact hκ.1, one_mul, (b κ hκ y).1])⟩
  have E := fun u => (sesquilinear_expansion_add_smul s_LocalZetaFunction_truncatedOperatorFiniteSum s_LocalZetaFunction_levelIffLocalLevel s_LocalZetaFunction_St_pi v _ f.pos μ M φ ω hω au Ψ hΨ x _ hx hy u e).symm.trans (z _ (emLin hx hy u))
  have a := au _ hy.1
  rw [ac x hx.2]
  refine (s_LocalZetaFunction_St_pi K _ ω _ _ _ f.pos hω a a a).2.2.2.2.1 ?_
  have e1 := E 1
  have e2 := E I
  rw [show TranslatedInnerProduct _ x 1 = 0 from z x hx, show TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x)) (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x) 1 = 0 from z _ hy] at e1 e2
  simp only [map_one, conj_I] at e1 e2
  linear_combination e1 / 2 + I / 2 * e2 + (TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x) (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x) 1 - TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x)) x 1) / 2 * I_sq

theorem bound (b : EpsilonFactors₂.Base K) : LevelBound K := fun m φ₀ h₀ v t j hf j0 ht fx => by
  set f : Form K := ⟨_, m.succ_pos, φ₀, h₀⟩
  have B := adelic_analysis_basis_statement K
  have L := s_eps K b
  have nt := ((B.nrm v t).2.1 j).1 ht
  have q0 := one_pos.trans (q1 v)
  have t0 : t ≠ 0 := norm_pos_iff.1 (nt ▸ zpow_pos q0 _)
  have t1 : ‖t‖ < 1 := nt ▸ zpow_lt_one_of_neg₀ (q1 v) (by omega)
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨d, hd, -⟩ := L.dif
  obtain ⟨e, e2, he⟩ := L.sgn f v hf
  obtain ⟨c, Pg, Qg, -, -, -, hG, hR, -⟩ := s_SelbergMembership_St_loc K v μ f hf
  obtain ⟨r, r0, g⟩ := L.gam f v e d hf he hd μ c Pg Qg hG hR
  obtain ⟨o, β, ho, po, -⟩ := LocalInverseRoots.form (v := v) hf
  obtain rfl := b.2.1.eq _ v β ⟨_, fun _ => o, has hf, fun _ => ho, by simpa using po⟩
  have hA : ∀ z ≠ 0, o z ≤ (lr (FunctorialLifts₂.sat f) v).count z := fun z z0 => by
    rw [po]
    split_ifs with h
    · rfl
    refine not_lt.1 fun p => h ⟨z0, ?_⟩
    have := s_WhittakerRays_St_half K v f z ((s_WhittakerRays_St_o1 K v f o hf ho z z0).1.1 p)
    rw [SatakeSystemBackground.ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
    rw [← Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 z0) 2) q0, Real.log_pow]
    push_cast; linarith
  have χ := (FunctionalEquationGrowth.chrD B (adelic_analysis_additive_character K).1 D hD v).1
  obtain ⟨-, hPL, ⟨κ, κ0, hFb⟩, cut⟩ := local_level_bound_fourier_transform K v μ m t _ χ t0 t1
  obtain ⟨V, V0, vol⟩ := LocalLevelBoundWhittakerSum.integralOperator_degree_zero_eq_mul (m := m) adelic_analysis_basis_statement adelicAnalysis_aux_three_holds s_GodementJacquet_St_lcF μ t0 t1
  obtain ⟨Φ, hΦ, rel, -⟩ := s_RecurrencesAndSeparation_St_lvl K v f hf (Subgroup.isOpen_of_mem_nhds
    ⟨⟨⟨{x | ∀ g, φ₀ (g * finitePlaceEmbedding v x) = φ₀ g}, fun x y g => by rw [map_mul, ← mul_assoc, y, x]⟩, fun g => by simp⟩, fun {x} h g => by rw [← h, map_inv, inv_mul_cancel_right]⟩
    (mem_of_superset (BigCellSupportInduction.kl_nhd B t t0) fun x hx => fx x hx.1 (LocalLevelBoundSimpleVector.row_of hx)))
  have fΦ : IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ := fun x hx hr g => by
    have ac : ∀ (F : G K (m + 1) → ℂ) g, act (.single (finitePlaceEmbedding v x) 1 - .single 1 1) F g = F (g * finitePlaceEmbedding v x) - F g := fun F g => by
      rw [act, Finsupp.sum_sub_index (fun _ _ _ => by ring), Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring), one_mul, one_mul, mul_one]
    rw [← sub_eq_zero, ← ac]
    refine congrFun (rel _ (fun y hy => ?_) (_root_.funext fun g => (ac φ₀ g).trans (sub_eq_zero.2 (fx x hx hr g)))) g
    obtain h | h := Finset.mem_union.1 (Finsupp.support_sub hy) <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exacts [RecurrencesAndSeparation_Lib_co.on_jFin (adelicAnalysis_aux_three_holds K _) v x, LocalLevelBoundSimpleVector.on_one _]
  obtain ⟨u, u0, u1, bi⟩ := s_LocalZetaFunction_St_bit K v _ _ hPL
  obtain ⟨M₀, -, hM₀⟩ := s_LocalZetaFunction_modulusWithGivenComponent K v (t * u) (mul_ne_zero t0 u0) (norm_mul t u ▸ (mul_le_of_le_one_left (norm_nonneg _) t1.le).trans u1.le)
  obtain ⟨M, φ, le, lt, hφ, -, -, C, -, fe⟩ := s_LocalZetaFunction_localFunctionalEquationOfLevel K v μ f c M₀ hf hG
  replace le := le v
  rw [hM₀, norm_mul] at le
  replace bi := bi _ (le.trans (mul_le_of_le_one_left (norm_nonneg _) t1.le))
  obtain ⟨-, hF, bi'⟩ := (s_LocalZetaFunction_St_loc2 K v _ μ _ _ χ (M.isUnit.map (pv v)).ne_zero lt).1 _ hPL
  obtain ⟨ψ, hψ, ne⟩ := vector (μ := μ) (e := 0) hφ hΦ ((s_LocalZetaFunction_levelIffLocalLevel K v _ M Φ).2 fun x hx => fΦ x hx.1 fun i =>
    (LocalLevelBoundSimpleVector.row_of hx i).trans (le.trans (mul_le_of_le_one_right (norm_nonneg _) u1.le))) lt.le hF (bi' bi) fun z => hΦ.1.ne (_root_.funext fun g => by
      have := congrFun z g
      rw [hFb, LocalLevelBoundFirstStep.integralOperator_cutoff_const_mul, vol _ _ Φ fΦ] at this
      simpa [κ0.ne', V0.ne'] using this)
  have cl := s_LocalZetaFunction_classClosedUnderSpan K f φ ψ _ hφ hψ.1 fun z => ne (by simp [z, tc, TranslatedInnerProduct, per])
  obtain ⟨p, hp, -⟩ := series (μ := μ) (N := j + (m + 1) * d v) ho hA cl hψ.2 hPL fun e he => by
    rw [cut e, io0]
    rw [((B.nrm v _).2.1 (-(j + (m + 1) * d v : ℕ))).2 (by rw [norm_div, norm_pow, hd D hD, nt, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul]; ring)]
    exact WithZero.exp_lt_exp.2 (by omega)
  obtain ⟨p', hp', n0'⟩ := series (μ := μ) (N := 0) ho hA cl hψ.2 hF fun e he => _root_.funext fun g => by
    rw [hFb, LocalLevelBoundFirstStep.integralOperator_cutoff_const_mul, LocalLevelBoundWhittakerSum.cut_neg adelic_analysis_basis_statement t (by simpa using he), io0]
    simp
  have := order hR.1 (mul_ne_zero (ofReal_ne_zero.2 r0.ne') (div_ne_zero (fun z => by simp [z] at e2) (n0 ((L.loc f v hf _ _ _).2 ⟨rfl, rfl⟩).2.1))) (n0' (by simpa using ne)) g
    (fe ψ hψ _ hPL bi _ _ _ _ _ _ hp hp' hR)
  have n : (f.n : ℤ) = m + 1 := rfl
  push_cast at this
  rw [n] at this
  linarith

end Level

theorem levelBound (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : LevelBound K :=
  Level.bound (base_of (G.ur ((analytic t).ramanujan K).1) ((analytic t).riemann K).2.1)

end GeneralLinearForms.MainTheorems₃.MaassForms₂
