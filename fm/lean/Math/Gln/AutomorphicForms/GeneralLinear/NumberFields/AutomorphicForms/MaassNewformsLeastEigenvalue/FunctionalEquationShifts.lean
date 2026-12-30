import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Theorem

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.Proofs₂ GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.SelbergMembership_one GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.EpsQ GeneralLinearForms.EpsilonFactors₂.eqn GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.SelbergMembership (ig)
variable {μ ν : Multiset ℂ} {N : ℝ} {ε : ℂ} {S : Finset (Pl ℚ)}

theorem shifts [AdeleTopologyProperties ℚ] (api : LocalRootRules ℚ) (lc : LocalDataRules ℚ) {f : Form ℚ} (hPar : Par f S (LanglandsGroupStatements.FunctorialLifts₂.sat f)) {d : Pl ℚ → ℕ} (hd : Dif d) (d0 : ∀ v ∉ S, d v = 0)
    {μ₀ : Measure ℝ} (hμ : IsSelfDualMeasure μ₀) {A : ArchimedeanParameters.UniformInfinitePlaces ℚ ℝ (ℚ →+* ℂ)} {L} (hL : ArchimedeanParameters.IsArchimedeanParameterList μ₀ A f L) (hν0 : ∀ x ∈ ν, 0 ≤ x.re) {k : ℤ}
    (hg : ∀ s, GaussianGammaProductRight ℝ (∑ i, (L i : Multiset CharacterEntry)) s * ig ν s = I ^ (-k) * GaussianGammaProductLeft ℝ (∑ i, (L i : Multiset CharacterEntry)) s * conj (ig ν (1 - conj s)))
    (h : HasFunctionalEquation q (lr (LanglandsGroupStatements.FunctorialLifts₂.sat f)) μ N ε) : μ = ν := by
  have cn := s_cancel
  obtain ⟨H, u, m, dH, pf, eu, -⟩ := G.std hPar
  have hq := (numberFieldPlaces_residueCard_holds ℚ).1
  have hEig : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hPar v hv⟩
  choose μ' hμ' using fun v : Pl ℚ => (s_GodementJacquet_St_lcF ℚ v).2.1
  choose c P Q _ _ _ hG hR hP _ using fun v => @s_SelbergMembership_St_loc ℚ _ _ _ v (μ' v) (hμ' v) f hEig
  choose e e2 he using fun v => lc.sgn f v hEig
  choose ρ hρ hE using fun v => lc.gam f v _ d hEig (he v) hd (μ' v) _ _ _ (hG v) (hR v)
  obtain ⟨r, hr, hFE⟩ := explicitFunctionalEquationStep_holds s_side ℚ μ₀ A hμ f S _ L μ' c P Q H u m d e hPar hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) dH pf hd d0 fun v _ => he v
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
  exact And.left <| elim (S := S) (ε' := (r / (ρ' * N' ^ (1 / 2 : ℝ)) : ℝ) * (I ^ k * w)) cn h dH (pf.2.2 3 (by norm_num))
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

theorem ratio (L : Multiset CharacterEntry) (h : ∀ x ∈ L, x.2.re = 0) : ∃ k : ℤ, ∀ s, GaussianGammaProductRight ℝ L s * ig (L.map fun x => ((x.1 % 2 : ℤ) : ℂ) + x.2) s =
    I ^ (-k) * GaussianGammaProductLeft ℝ L s * conj (ig (L.map fun x => ((x.1 % 2 : ℤ) : ℂ) + x.2) (1 - conj s)) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, by simp [GaussianGammaProductRight, GaussianGammaProductLeft, ig]⟩
  | cons x L ih =>
    obtain ⟨k, hk⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have d : dd ℝ = 1 := by simp [dd]
    have w (i : ℤ) : ((wt ℝ i : ℕ) : ℂ) = ((i % 2 : ℤ) : ℂ) := by
      rw [wt, ite_eq_left d, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)]
    have z : conj x.2 = -x.2 := Complex.ext (by simp [h x (Multiset.mem_cons_self _ _)]) (by simp)
    refine ⟨wt ℝ x.1 + k, fun s => ?_⟩
    have g : conj (Gammaℝ (1 - conj s + (((x.1 % 2 : ℤ) : ℂ) + x.2))) = Gammaℝ (1 - (s + x.2) + ((x.1 % 2 : ℤ) : ℂ)) := by
      rw [Gammaℝ, Gammaℝ, map_mul, ← Gamma_conj, conj_rpow Real.pi_pos.le]
      congr 2 <;> simp only [map_div₀, map_neg, map_add, map_sub, map_one, conj_conj, z, map_intCast, map_ofNat] <;> ring
    have := hk s
    simp only [GaussianGammaProductRight, GaussianGammaProductLeft, ig, Multiset.map_cons, Multiset.prod_cons, map_mul, map_inv₀, g] at this ⊢
    rw [iR, iL, iL, ite_eq_left d, ite_eq_left d, w, w, Int.neg_emod_two, neg_add, zpow_add₀ I_ne_zero, show s + (((x.1 % 2 : ℤ) : ℂ) + x.2) = s + x.2 + ((x.1 % 2 : ℤ) : ℂ) by ring]
    linear_combination (exp ((s + x.2) ^ 2) * I ^ (-(wt ℝ x.1 : ℤ)) * (Gammaℝ (1 - (s + x.2) + ((x.1 % 2 : ℤ) : ℂ)))⁻¹ * (Gammaℝ (s + x.2 + ((x.1 % 2 : ℤ) : ℂ)))⁻¹) * this

theorem s_shift : St_shift := fun t _ m F X _ im μ N ε h => by
  have an := (MainTheorems₃.withNewforms t).1.1.1.2.2.1
  have b := base_of (G.ur (an.ramanujan ℚ).1) (an.riemann ℚ).2.1
  have lc := s_eps ℚ b
  obtain ⟨d, hd, d0⟩ := lc.dif
  obtain ⟨S, hS⟩ := par F
  have im (x) (hx : x ∈ (X.L : Multiset CharacterEntry)) : x.2.re = 0 := im _ (Multiset.mem_map_of_mem _ hx)
  obtain ⟨k, hk⟩ := ratio _ im
  refine shifts (S := S ∪ (eventually_cofinite.1 d0).toFinset) (k := k) b.2.1 lc (fun v hv => hS v fun x => hv (Finset.mem_union_left _ x)) hd
    (fun v hv => by_contra fun x => hv (Finset.mem_union_right _ (by simpa))) X.sd X.isL (fun z hz => ?_) ?_ (X.b_lr t ▸ h)
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    rw [add_re, im x hx, intCast_re, add_zero]
    exact_mod_cast Int.emod_nonneg _ two_ne_zero
  · rwa [Finset.sum_eq_single X.τ (fun τ _ x => (x (tau_eq _ _)).elim) (by simp)]

end GeneralLinearForms.Least
