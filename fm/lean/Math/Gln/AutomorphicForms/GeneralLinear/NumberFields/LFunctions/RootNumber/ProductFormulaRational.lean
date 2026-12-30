import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.Proofs₂ GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.SelbergMembership_one GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
namespace EpsQ
open eqn
variable {β : Sys ℚ} {μ ν : Multiset ℂ} {N N' : ℝ} {ε ε' : ℂ} {S : Finset (Pl ℚ)}

theorem primes : ∃ e : Nat.Primes ≃ Pl ℚ, (∀ p, q (e p) = (p : ℕ)) ∧ ∀ (β : Sys ℚ) μ N ε, HasFunctionalEquation q β μ N ε ↔ HasRationalFunctionalEquation (β ∘ e) μ N ε := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have h (p) : q (e p) = (p : ℕ) := by rw [q, (he p).1]
  refine ⟨e, h, fun β μ N ε => ⟨fun ⟨⟨D, r⟩, m, n, a, T, Λ, d, f, E⟩ => ⟨⟨D, fun _ => r _⟩, m, n, a, T, Λ, d, f, fun s hs => ?_⟩,
    fun ⟨⟨D, r⟩, m, n, a, T, Λ, d, f, E⟩ => ⟨⟨D, e.surjective.forall.2 r⟩, m, n, a, T, Λ, d, f, fun s hs => e.hasProd_iff.1 ?_⟩⟩⟩
  · simpa only [Function.comp_def, h] using e.hasProd_iff.2 (E s hs)
  · simpa only [Function.comp_def, h] using E s hs

theorem elim (c : St_cancel) (h : HasFunctionalEquation q β μ N ε) {H : ℂ → ℂ} {T' : Multiset ℝ} (dH : Differentiable ℂ H) (H0 : H 3 ≠ 0) (eu : IsEuler S (fun v => eulerFactorPolynomial (β v)) fun s => H s / G.pol T' s)
    (m' : ∀ x ∈ ν, 0 ≤ x.re) (hN' : 0 < N') (fe : ∀ s, H s * st (loc S β ν) s * st (G.pol T') s = ε' * (N' : ℂ) ^ (1 / 2 - s) * st H s * loc S β ν s * G.pol T' s) : μ = ν ∧ N = N' ∧ ε = ε' := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  obtain ⟨π, hπ, -⟩ := primes
  have dP := G.pol_diff T'
  have E : (fun s => Λ s * loc S β μ s * G.pol T' s) = fun s => H s * ((N : ℂ) ^ (s / 2) * pole T s) :=
    AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 3) (fun z _ => ((d.mul (G.loc_diff S β μ)).mul dP).analyticAt z) (fun z _ => (dH.mul ((G.pow_diff hN).mul (pole_diff T))).analyticAt z) <| by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 2 < re 3 by norm_num)] with s (hs : 2 < s.re)
      have := (e s hs).unique (B.growthK.all.1 (G.less (g := fun v => (eulerFactorPolynomial (β v) (qs v s))⁻¹) S.empty_subset (eu s hs)))
      rwa [Finset.sdiff_empty, Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ (G.prod_eulerFactor_ne_zero (fun v _ z hz => ((r v).2 z hz).2) (two_pos.trans hs)), div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (G.pow_ne hN _) (pole_ne T (one_lt_two.trans hs))) (G.pol_ne T' (one_lt_two.trans hs).ne'), mul_assoc (Λ s), mul_comm (ig μ s)] at this
  have dU {N : ℝ} (hN : 0 < N) (ε : ℂ) μ μ' : Differentiable ℂ fun s => ε * (N : ℂ) ^ (1 / 2 - s) * loc S β μ s * conj (loc S β μ' (1 - conj s)) :=
    ((((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 hN.ne'))).const_mul _).mul (G.loc_diff S β μ)).mul (st_diff (G.loc_diff S β μ'))
  have cN (s : ℂ) : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = N ^ (1 / 2 - s) * N ^ (s / 2) := by
    rw [conj_rpow hN.le, ← cpow_add _ _ (ofReal_ne_zero.2 hN.ne')]
    congr 1; simp [map_ofNat]; ring
  have U_eq (μ) : U (S.map π.symm.toEmbedding) (β ∘ π) μ = loc S β μ := funext fun s => by
    simp only [U, loc, ig, qs, mul_comm, Finset.prod_map, ← ofReal_natCast, ← hπ]; simp
  refine (c (S.map π.symm.toEmbedding) (β ∘ π) (β ∘ π) μ ν N N' ε ε' (fun p _ z hz => (Multiset.mem_add.1 hz).elim ((r _).2 z) ((r _).2 z)) (fun z hz => (Multiset.mem_add.1 hz).elim (m z) (m' z)) hN hN'
    (norm_ne_zero_iff.1 (hε ▸ one_ne_zero)) ?_).2
  simp only [U_eq]
  refine entire_mul_right_cancel (dU hN _ _ _) (dU hN' _ _ _) ((d.mul dP).mul (st_diff dP)) (fun z => mul_ne_zero (mul_ne_zero (fun z => ?_) (G.pol_ne T' (by norm_num)))
    ((map_ne_zero _).2 (G.pol_ne T' (by norm_num))) (congrFun z 3)) fun s => ?_
  · exact mul_ne_zero H0 (mul_ne_zero (G.pow_ne hN _) (pole_ne T (by norm_num))) ((congrFun E 3).symm.trans (by simp [z]))
  have h1 := congrFun E s
  have h2 := congrArg conj (congrFun E (1 - conj s))
  have h3 := fe s
  simp only [map_mul, pole_refl, cN, Pi.mul_apply, st] at h1 h2 h3 ⊢
  rw [f s] at h1 ⊢
  linear_combination ε * ((N : ℂ) ^ (1 / 2 - s) * (conj (loc S β ν (1 - conj s)) * conj (G.pol T' (1 - conj s)) * h1 + (N : ℂ) ^ (s / 2) * pole T s * h3) -
    ε' * (N' : ℂ) ^ (1 / 2 - s) * loc S β ν s * G.pol T' s * h2)

theorem has {f : Form ℚ} (hf : Eigen f) : Has ⟨1, fun _ => f, 0⟩ (LanglandsGroupStatements.FunctorialLifts₂.sat f) := ⟨fun _ => rfl, hf.mono fun v h => ⟨fun _ => _, fun _ => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat h, by simp⟩⟩

open GeneralLinearForms.ArchimedeanWhittaker in
theorem single (cn : St_cancel) (fx : FeX) (ar : St_arch) (ev : Main.Everywhere ℚ) [AdeleTopologyProperties ℚ] (api : LocalRootRules ℚ) (lc : LocalDataRules ℚ) {f : Form ℚ} (hPar : Par f S (LanglandsGroupStatements.FunctorialLifts₂.sat f))
    {d : Pl ℚ → ℕ} (hd : Dif d) (d0 : ∀ v ∉ S, d v = 0) (h : HasFunctionalEquation q (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f)) μ N ε) :
    ∃ k : ℤ, μ.sum.re = k ∧ N = ∏ v ∈ S, q v ^ ((epsilonExponentAndRootNumber v f).1 + f.n * d v) ∧ ε = I ^ k * ∏ v ∈ S, (epsilonExponentAndRootNumber v f).2 := by
  obtain ⟨H, u, m, dH, pf, eu, -⟩ := G.std hPar
  have t : f.IsTemperedAtAlmostAllPlaces := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hPar v hv, G.ur ev f v _ (hPar v hv)⟩
  obtain ⟨μ₀, hμ⟩ := s_ArchimedeanParameters_St_sd.1
  obtain ⟨A, hA⟩ := s_ArchimedeanParameters_St_arR ℚ
  have hq := (numberFieldPlaces_residueCard_holds ℚ).1
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := s_ArchimedeanParameters_St_cs ℚ f S _ hPar
  obtain ⟨L, hL, -⟩ := archimedean_models_model_statement ℚ ℝ μ₀ (ℚ →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hEig : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hPar v hv⟩
  choose μ' hμ' using fun v : Pl ℚ => (s_GodementJacquet_St_lcF ℚ v).2.1
  choose c P Q _ _ _ hG hR hP _ using fun v => @s_SelbergMembership_St_loc ℚ _ _ _ v (μ' v) (hμ' v) f hEig
  choose e e2 he using fun v => lc.sgn f v hEig
  choose ρ hρ hE using fun v => lc.gam f v _ d hEig (he v) hd (μ' v) _ _ _ (hG v) (hR v)
  obtain ⟨r, hr, hFE⟩ := fx ℚ μ₀ A hμ f S _ L μ' c P Q H u m d e hPar hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) dH pf hd d0 fun v _ => he v
  obtain ⟨κ, β₀, hκ, hgm⟩ := s_FunctionalEquationLevel_St_gam ℚ μ₀ A f S _ L hμ hPar hL
  obtain ⟨ν, c₀, hν, hν0, hc₀, hg⟩ := s_SelbergMembership_St_gam (∑ i, (L i : Multiset CharacterEntry)) κ β₀ hκ (by
      intro x hx
      obtain ⟨τ, -, hx⟩ := Multiset.mem_sum.1 hx
      obtain ⟨g, l, h1, h2, h4⟩ := G.tI ev f t τ
      refine h4 _ ?_
      rw [hzL numberFieldPlaces_residueCard_holds satake_uniqueness s_ArchimedeanParameters_St_infU μ₀ A f g L hμ (fun n τ e => (hA n τ).2 e) hL h1 τ l h2]
      exact Multiset.mem_map_of_mem _ hx)
    (by rw [EL_sum_eq_prod, ER_sum_eq_prod]; exact hgm) (analyticOrderAt_gamma_factor_le numberFieldPlaces_residueCard_holds number_field_places_third_quadratic_statement s_RankinSelbergIntegrals_St_ok0 gamma_factors_entire_gaussian_decay s_WhittakerExponentBound_characterValuesInfinite godement_jacquet_ramified_twist every_place_dirichlet_statement s_PairGroupings_St_pf0 μ₀ A f S _ L hμ hPar hL)
  obtain ⟨k, hk, rfl⟩ := ar _ ν c₀ hc₀ hν hg
  rw [← EL_sum_eq_prod, ← ER_sum_eq_prod] at hFE
  have w1 : ‖∏ v ∈ S, (epsilonExponentAndRootNumber v f).2‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun v _ => ((lc.loc f v hEig _ _ _).2 ⟨rfl, rfl⟩).2.1
  have e0 : ∏ v ∈ S, e v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ z => by simpa [z] using e2 v
  have ρ0 : 0 < ∏ v ∈ S, ρ v := Finset.prod_pos fun v _ => hρ v
  have q0 (v : Pl ℚ) : 0 < q v := two_pos.trans_le (hq v)
  have hP (s) : FunctionalEquationLevel.pe S P s * ∏ v ∈ S, eulerFactorPolynomial (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f) v) (qs v s) = (∏ v ∈ S, ρ v : ℝ) * ((∏ v ∈ S, e v) / ∏ v ∈ S, (epsilonExponentAndRootNumber v f).2) *
      ((∏ v ∈ S, q v ^ ((epsilonExponentAndRootNumber v f).1 + f.n * d v) : ℝ) : ℂ) ^ s * FunctionalEquationLevel.pe S Q s * conj (∏ v ∈ S, eulerFactorPolynomial (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f) v) (qs v (1 - conj s))) := by
    have p := fun v (_ : v ∈ S) => zpow_pos (q0 v) ((epsilonExponentAndRootNumber v f).1 + f.n * d v)
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Finset.prod_pos p).ne'), ← ofReal_log (Finset.prod_pos p).le, Real.log_prod fun v hv => (p v hv).ne', ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp only [FunctionalEquationLevel.pe, map_prod, ofReal_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hE v (qs v s) (by rw [qs_eq_exp_neg_log_mul v (hq v)]; exact Complex.exp_ne_zero _), eul', conj_one_div_q_mul_qs v (hq v)]
    congr 3
    rw [qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_int_mul, Real.log_zpow]
    congr 1; push_cast; ring
  have N0 : 0 < ∏ v ∈ S, q v ^ ((epsilonExponentAndRootNumber v f).1 + f.n * d v) := Finset.prod_pos fun v _ => zpow_pos (q0 v) _
  generalize ∏ v ∈ S, q v ^ ((epsilonExponentAndRootNumber v f).1 + f.n * d v) = N' at *
  generalize ∏ v ∈ S, (epsilonExponentAndRootNumber v f).2 = w at *
  generalize ∏ v ∈ S, ρ v = ρ' at *
  have dQ := FunctionalEquationGrowth.differentiable_prod_eval_cpow hq S Q
  have dL := (gamma_factors_entire_gaussian_decay ℝ (∑ i, (L i : Multiset CharacterEntry))).1
  have dl := G.loc_diff S (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f)) ν
  have dP := G.pol_diff (Multiset.replicate m u)
  have x0 : 0 < r / (ρ' * N' ^ (1 / 2 : ℝ)) := by positivity
  obtain ⟨rfl, rfl, hε⟩ := elim (S := S) (ε' := (r / (ρ' * N' ^ (1 / 2 : ℝ)) : ℝ) * (I ^ k * w)) cn h dH (pf.2.2 3 (by norm_num))
    (fun s hs => by convert eu s hs using 4 with v; beta_reduce; rw [(api.sat _ _ (has hEig)).2 v (LanglandsGroupStatements.FunctorialLifts₂.sat f v) ⟨fun _ => _, fun _ => hPar v v.2, by simp⟩]) hν0 N0
    (entire_mul_right_cancel ((dH.mul (st_diff dl)).mul (st_diff dP)) ((((((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 N0.ne'))).const_mul _).mul (st_diff dH)).mul dl).mul dP) (dQ.mul dL)
      (mul_ne_zero_of_differentiable dQ dL (FunctionalEquationGrowth.prod_eval_cpow_ne_zero hq S Q fun v _ => (hR v).1) (by rw [EL_sum_eq_prod]; exact (FunctionalEquationGrowth.far_ne s_EisensteinSums_realGammaFactorsNoZerosFar fun i => (L i : Multiset CharacterEntry)).1)) fun s => by
      have h1 := hFE s
      have h2 := hP s
      have h3 := hg s
      have w0 : w ≠ 0 := norm_ne_zero_iff.1 (w1 ▸ one_ne_zero)
      have := G.pow_ne N0 s
      have := G.pow_ne N0 (1 / 2)
      have := ofReal_ne_zero.2 ρ0.ne'
      have := zpow_ne_zero k I_ne_zero
      have y : ρ' * ((∏ v ∈ S, e v) / w) * (N' : ℂ) ^ s * I ^ (-k) * ((r / (ρ' * N' ^ (1 / 2 : ℝ)) : ℝ) * (I ^ k * w) * (N' : ℂ) ^ (1 / 2 - s)) = r * ∏ v ∈ S, e v := by
        rw [cpow_sub _ _ (ofReal_ne_zero.2 N0.ne'), zpow_neg, ofReal_div, ofReal_mul, ofReal_cpow N0.le]
        push_cast
        field_simp
      have p : conj (1 - conj s - 1 - u * I) = u * I - s := by simp; ring
      refine mul_left_cancel₀ (a := ρ' * ((∏ v ∈ S, e v) / w) * (N' : ℂ) ^ s * I ^ (-k)) (by simp [*]) ?_
      simp only [st, loc, ← ig.eq_1, G.pol, Multiset.map_replicate, Multiset.prod_replicate, map_mul, map_pow, p, Pi.mul_apply]
      rw [map_sub, map_one, ← y, ofReal_zero, zero_mul, Complex.exp_zero] at h1
      generalize ρ' * ((∏ v ∈ S, e v) / w) * (N' : ℂ) ^ s = C at *
      linear_combination ((∏ v ∈ S, eulerFactorPolynomial (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f) v) (qs v s)) * ig ν s) * h1 - H s * (u * I - s) ^ m * (GaussianGammaProductRight ℝ (∑ i, (L i : Multiset CharacterEntry)) s * ig ν s * h2 +
        C * FunctionalEquationLevel.pe S Q s * conj (∏ v ∈ S, eulerFactorPolynomial (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f) v) (qs v (1 - conj s))) * h3))
  have := h.norm
  rw [hε, norm_mul, norm_mul, w1, norm_zpow, norm_I, one_zpow, mul_one, mul_one, norm_real, Real.norm_of_nonneg x0.le] at this
  exact ⟨k, hk, rfl, by rw [hε, this, ofReal_one, one_mul]⟩

end EpsQ
open EpsQ

theorem rationalRootNumberProductStep_holds : RationalRootNumberProductStep := by
  intro cn E zt fx ar ev _ ⟨⟨_, api, ex⟩, lc, un, o, _, ho⟩ Y γ hY
  obtain ⟨d, hd, d0⟩ := lc.dif
  have q1 (v : Pl ℚ) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds ℚ).1 v)
  replace d0 : ∀ v, d v = 0 := fun v => by_contra fun hv => by
    have eo : Eigen o := .of_forall fun v => ⟨_, ho v⟩
    obtain ⟨_, _, z⟩ := zt ℚ
    rw [← show lr (LanglandsGroupStatements.FunctorialLifts₂.sat o) = ch 1 from funext fun v => (api.sat _ _ (has eo)).2 v _ ⟨fun _ => _, fun _ => ho v, by simp [ch]⟩] at z
    obtain ⟨-, -, n, -⟩ := single (S := (eventually_cofinite.1 d0).toFinset) cn fx ar ev api lc (fun v _ => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, ho v⟩) hd (by simp) z
    simp only [un o _ _ d eo (ho _) hd, Rat.numberField_discr, zero_add, ← Nat.cast_mul, zpow_natCast] at n
    refine n.not_lt ((Finset.prod_lt_prod_of_nonempty₀ (f := 1) (by simp) (fun v hv => one_lt_pow₀ (q1 v) ?_) ⟨v, by simpa⟩).trans_eq' (by simp))
    simpa [o.pos.ne'] using hv
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl ℚ), ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (γ v) := ⟨(eventually_cofinite.1 hY.2).toFinset, by simp⟩
  have par (i) : Par (Y.f i) S (LanglandsGroupStatements.FunctorialLifts₂.sat (Y.f i)) := fun v hv => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, (hS v hv).choose_spec.1 i⟩
  have eig (i) : Eigen (Y.f i) := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, par i v hv⟩
  have off (v) (hv : v ∉ S) : cond Y v = 0 ∧ root Y v = 1 := by simp [cond, root, un _ v _ d (eig _) (par _ v hv) hd, d0]
  have wa (i) := (api.sat _ _ (has (eig i))).1
  choose μ N ε h using fun i => ex _ (wa i)
  choose k hk hN hε using fun i => single cn fx ar ev api lc (par i) hd (fun v _ => d0 v) (h i)
  obtain ⟨π, -, hπ⟩ := primes
  have sum (t : Finset (Fin Y.r)) : HasRationalFunctionalEquation (lr (∑ i ∈ t, LanglandsGroupStatements.FunctorialLifts₂.sat (Y.f i)) ∘ π) (∑ i ∈ t, μ i) (∏ i ∈ t, N i) (∏ i ∈ t, ε i) := by
    induction t using Finset.induction_on with
    | empty => simpa [api.add.1] using E.zero
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi, api.add.2 _ _ (wa i) (LanglandsGroupStatements.IsWeaklyAutomorphic.sum t _ fun i _ => wa i)]
      exact E.add ((hπ ..).1 (h i)) ih
  refine ⟨S.eventually_cofinite_notMem.mono off, ex _ (api.sat _ _ hY).1, fun μ' N' ε' h' => ?_⟩
  rw [api.congr γ (∑ i, LanglandsGroupStatements.FunctorialLifts₂.sat (Y.f i)) (hY.2.mono fun v ⟨b, hb, e⟩ => by simp [e, hY.1 _, LanglandsGroupStatements.FunctorialLifts₂.sat_eq (hb _)])] at h'
  obtain ⟨-, rfl, rfl, rfl⟩ := E.uniq ((hπ ..).1 h') (sum _) .rfl
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v => not_imp_comm.1 fun hv => by simp [off v hv],
    finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v => not_imp_comm.1 fun hv => by simp [off v hv]]
  have zs {R : Type} [Field R] {a : R} (a0 : a ≠ 0) (j : Fin Y.r → ℤ) : a ^ ∑ i, j i = ∏ i, a ^ j i :=
    (Finset.univ : Finset (Fin Y.r)).induction_on (by simp) fun i t hi ih => by rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ a0, ih]
  refine ⟨∑ i, k i, by simp [← hk, Multiset.sum_sum], ?_, ?_⟩
  · simp [hN, d0, cond, zs (one_pos.trans (q1 _)).ne', Finset.prod_comm (s := S), Rat.numberField_discr]
  · simp [hε, root, zs I_ne_zero, Finset.prod_comm (s := S), Finset.prod_mul_distrib]

end GeneralLinearForms.EpsilonFactors₂
