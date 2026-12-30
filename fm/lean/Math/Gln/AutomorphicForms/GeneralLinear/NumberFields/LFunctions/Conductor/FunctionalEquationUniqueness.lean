import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.LocalFactorsAgree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ContinuationSizes

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.LanglandsGroupStatements (inductionToRat)
open GeneralLinearForms.SelbergMembership (ig)
variable {β β' : Nat.Primes → Multiset ℂ} {μ μ' : Multiset ℂ} {N N' : ℝ} {ε ε' s : ℂ}
namespace eqn
open cancel

abbrev pole (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod

theorem pole_diff (T : Multiset ℝ) : Differentiable ℂ (pole T) := G.dprod T (fun τ s => (s - τ * I) * (s - 1 - τ * I)) fun _ => by fun_prop

theorem pole_ne (T : Multiset ℝ) (hs : 1 < s.re) : pole T s ≠ 0 := by
  simpa only [Multiset.prod_map_mul] using mul_ne_zero (G.imaginaryAxisPolynomial_ne_zero T (by linarith)) (G.pol_ne T hs.ne')

theorem pole_refl (T : Multiset ℝ) (s : ℂ) : conj (pole T (1 - conj s)) = pole T s := by
  rw [map_multiset_prod, Multiset.map_map]
  congr 2; ext; simp; ring

theorem conj_rpow {x : ℝ} (hx : 0 ≤ x) (w : ℂ) : conj ((x : ℂ) ^ w) = x ^ conj w := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx]; exact Real.pi_pos.ne), conj_ofReal]

theorem euler_ne {D : ℕ} {x : ℂ} (h : ∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ ≤ 1) (hs : 1 < s.re) (e : HasProd (fun p => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) x) : x ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun p => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹ - 1)
    (fun p => by simpa using eul_ne p (fun z hz => ((h p).2 z hz).2) (one_pos.trans hs))
    (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) ((Nat.Primes.summable_rpow.2 (neg_lt_neg hs)).mul_left (4 ^ D)))
  · simpa [e.tprod_eq] using this
  have q2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  refine (G.eul_bd _ (fun z hz => ((h p).2 z hz).2) ?_).trans ?_ <;> rw [norm_natCast_cpow_of_pos p.2.pos, neg_re]
  · refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_lt_neg hs).le).trans ?_
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le two_pos q2
  · gcongr
    exacts [by norm_num, (h p).1]

theorem uniq (c : St_cancel) (h : HasRationalFunctionalEquation β μ N ε) (h' : HasRationalFunctionalEquation β' μ' N' ε') (ev : β =ᶠ[cofinite] β') : β = β' ∧ μ = μ' ∧ N = N' ∧ ε = ε' := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  obtain ⟨⟨D', r'⟩, m', hN', -, T', Λ', d', f', e'⟩ := h'
  simp only [ofReal_natCast] at e e'
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ p ∉ S, β p = β' p := ⟨(eventually_cofinite.1 ev).toFinset, by simp⟩
  have off {β : Nat.Primes → Multiset ℂ} {s x : ℂ} (r : ∀ p, ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ ≤ 1) (hs : 0 < s.re) (e : HasProd (fun p => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) x) :
      HasProd (fun p => if p ∈ S then 1 else (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (x * ∏ p ∈ S, eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s))) := by
    convert e.mul (hasProd_prod_of_ne_finset_one (s := S) (f := fun p => if p ∈ S then eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)) else 1) fun p hp => ite_eq_right hp) using 2 with p
    · split_ifs <;> simp [eul_ne p (fun z hz => (r p z hz).2) hs]
    · simp
  have E : (fun s => Λ s * U S β μ s * ((N' : ℂ) ^ (s / 2) * pole T' s)) = fun s => Λ' s * U S β' μ' s * ((N : ℂ) ^ (s / 2) * pole T s) :=
    AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 3) (fun z _ => ((d.mul (U_diff S β μ)).mul ((G.pow_diff hN').mul (pole_diff T'))).analyticAt z)
      (fun z _ => ((d'.mul (U_diff S β' μ')).mul ((G.pow_diff hN).mul (pole_diff T))).analyticAt z) <| by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 2 < re 3 by norm_num)] with s (hs : 2 < s.re)
      have := (off (fun p => (r p).2) (two_pos.trans hs) (e s hs)).unique (by
        convert off (fun p => (r' p).2) (two_pos.trans hs) (e' s hs) using 2 with p
        split_ifs with hp
        exacts [rfl, by rw [hS p hp]])
      rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (G.pow_ne hN _) (pole_ne T (one_lt_two.trans hs)))
        (mul_ne_zero (G.pow_ne hN' _) (pole_ne T' (one_lt_two.trans hs))), mul_assoc (Λ s), mul_assoc (Λ' s)] at this
  have dU {N : ℝ} (hN : 0 < N) (ε : ℂ) β μ β' μ' : Differentiable ℂ fun s => ε * (N : ℂ) ^ (1 / 2 - s) * U S β μ s * conj (U S β' μ' (1 - conj s)) :=
    ((((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 hN.ne'))).const_mul _).mul (U_diff S β μ)).mul (st_diff (U_diff S β' μ'))
  have cN {N : ℝ} (hN : 0 < N) (s : ℂ) : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = N ^ (1 / 2 - s) * N ^ (s / 2) := by
    rw [conj_rpow hN.le, ← cpow_add _ _ (ofReal_ne_zero.2 hN.ne')]
    congr 1; simp [map_ofNat]; ring
  obtain ⟨k, k'⟩ := c S β β' μ μ' N N' ε ε' (fun p _ z hz => (Multiset.mem_add.1 hz).elim ((r p).2 z) ((r' p).2 z)) (fun z hz => (Multiset.mem_add.1 hz).elim (m z) (m' z)) hN hN'
    (norm_ne_zero_iff.1 (hε ▸ one_ne_zero)) (entire_mul_right_cancel (dU hN _ _ _ _ _) (dU hN' _ _ _ _ _) ((d.mul (pole_diff T')).mul ((G.pow_diff hN).mul (G.pow_diff hN')))
      (fun z => mul_ne_zero (mul_ne_zero (fun z => euler_ne r (by norm_num) (e 3 (by norm_num)) (by simp [z])) (pole_ne T' (by norm_num)))
        (mul_ne_zero (G.pow_ne hN _) (G.pow_ne hN' _)) (congrFun z 3)) fun s => by
      have h1 := congrFun E s
      have h2 := congrArg conj (congrFun E (1 - conj s))
      simp only [map_mul, pole_refl, cN hN, cN hN', Pi.mul_apply] at h1 h2 ⊢
      rw [f s] at h1 ⊢
      rw [f' s] at h1
      linear_combination ε * (N : ℂ) ^ (s / 2) * (conj (U S β' μ' (1 - conj s)) * (N : ℂ) ^ (1 / 2 - s) * h1 - ε' * U S β' μ' s * h2))
  exact ⟨funext fun p => (em (p ∈ S)).elim (k p) (hS p), k'⟩

theorem add (h : HasRationalFunctionalEquation β μ N ε) (h' : HasRationalFunctionalEquation β' μ' N' ε') : HasRationalFunctionalEquation (β + β') (μ + μ') (N * N') (ε * ε') := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  obtain ⟨⟨D', r'⟩, m', hN', hε', T', Λ', d', f', e'⟩ := h'
  refine ⟨⟨D + D', fun p => ⟨by simpa using add_le_add (r p).1 (r' p).1, fun z hz => (Multiset.mem_add.1 hz).elim ((r p).2 z) ((r' p).2 z)⟩⟩,
    fun z hz => (Multiset.mem_add.1 hz).elim (m z) (m' z), mul_pos hN hN', by simp [hε, hε'], T + T', Λ * Λ', d.mul d', fun s => ?_, fun s hs => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, f s, f' s, map_mul]; ring
  · convert (e s hs).mul (e' s hs) using 1
    · funext v; rw [Pi.add_apply, G.eul_add, mul_inv]
    · simp only [ig, Pi.mul_apply, ofReal_mul, mul_cpow_ofReal_nonneg hN.le hN'.le, Multiset.map_add, Multiset.prod_add]; ring

theorem twist (τ : ℝ) (h : HasRationalFunctionalEquation β μ N ε) : HasRationalFunctionalEquation (fun p => (β p).map (((p : ℕ) : ℂ) ^ (τ * I) * ·)) (μ.map (· - τ * I)) N (ε * (N : ℂ) ^ (τ * I)) := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  have N0 := ofReal_ne_zero.2 hN.ne'
  refine ⟨⟨D, fun p => ⟨by simpa using (r p).1, Multiset.forall_mem_map_iff.2 fun z hz => ?_⟩⟩, by simpa using m, hN, by simp [hε, norm_cpow_eq_rpow_re_of_pos hN],
    T.map (· + τ), fun s => (N : ℂ) ^ (τ * I / 2) * Λ (s - τ * I), by fun_prop, fun s => ?_, fun s hs => ?_⟩
  · simpa [norm_natCast_cpow_of_pos p.2.pos, p.2.ne_zero] using (r p).2 z hz
  · have : (N : ℂ) ^ (τ * I / 2) = N ^ (τ * I) * conj ((N : ℂ) ^ (τ * I / 2)) := by
      rw [conj_rpow hN.le, ← cpow_add _ _ N0]
      congr 1; simp [map_ofNat]; ring
    beta_reduce
    rw [map_mul, f, show 1 - conj (s - τ * I) = 1 - conj s - τ * I by simp; ring]
    linear_combination ε * conj (Λ (1 - conj s - τ * I)) * this
  · convert e (s - τ * I) (by simpa using hs) using 1
    · funext p
      rw [ofReal_natCast, neg_sub, sub_eq_add_neg, cpow_add _ _ (Nat.cast_ne_zero.2 p.2.ne_zero)]
      simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp, mul_assoc, mul_left_comm]
    · simp only [ig, Multiset.map_map, Function.comp, sub_div, cpow_sub _ _ N0]
      rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_assoc, mul_comm]
      congr 4
      · congr 1; ext; congr 2; ring
      · ext; push_cast; ring

theorem star (h : HasRationalFunctionalEquation β μ N ε) : HasRationalFunctionalEquation (fun p => (β p).map conj) (μ.map conj) N (conj ε) := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  have g (z : ℂ) : conj (Gammaℝ z) = Gammaℝ (conj z) := by
    simp [Gammaℝ, conj_rpow Real.pi_pos.le, ← Gamma_conj, map_ofNat]
  refine ⟨⟨D, by simpa using r⟩, by simpa using m, hN, by simpa using hε, T.map (-·), fun s => conj (Λ (conj s)), LanglandsGroupStatements.st_diff d, fun s => by beta_reduce; rw [f]; simp, fun s hs => ?_⟩
  convert (e (conj s) hs).map conj continuous_conj using 1
  · funext p
    simp only [eulerFactorPolynomial, Function.comp, map_inv₀, map_multiset_prod, Multiset.map_map, map_sub, map_mul, map_one, conj_rpow (Nat.cast_nonneg _), map_neg, conj_conj]
  · simp [ig, map_multiset_prod, conj_rpow hN.le, g, map_ofNat]

theorem down_iff (K : Type) [Field K] [NumberField K] (β : Sys K) μ N ε (h : ∃ D, ∀ v, (β v).card ≤ D ∧ ∀ z ∈ β v, z ≠ 0 ∧ ‖z‖ ≤ 1) : HasFunctionalEquation q β μ N ε ↔ HasRationalFunctionalEquation (down β) μ N ε := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have dn (p) : down β p = inductionToRat β (e p) := by
    rw [down, show {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} from Set.ext <| e.surjective.forall.2 fun l => by
      rw [Set.mem_ofPred, ((he l).2 p).1, Nat.prime_dvd_prime_iff_eq l.2 p.2, Set.mem_singleton_iff, e.apply_eq_iff_eq, Nat.Primes.coe_nat_inj], finsum_mem_singleton]
  obtain ⟨D, r⟩ := h
  have key {s : ℂ} (hs : 2 < s.re) (x) : HasProd (fun v => (eulerFactorPolynomial (β v) ((q v : ℂ) ^ (-s)))⁻¹) x ↔ HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (down β p) ((((p : ℕ) : ℝ) : ℂ) ^ (-s)))⁻¹) x := by
    have p := (G.conv (S := ∅) (fun v _ => ⟨(r v).1, fun z hz => ((r v).2 z hz).2⟩) (one_lt_two.trans hs)).hasProd
    have p' := e.hasProd_iff.2 ((B.growthK.all (f := fun v => (eulerFactorPolynomial (inductionToRat β v) (qs v s))⁻¹)).1 (G.up (S₀ := ∅) (fun _ => by simp) p))
    rw [B.growthK.all (f := fun v => (eulerFactorPolynomial (β v) (qs v s))⁻¹)] at p
    simp only [Function.comp_def, ← dn, qs.eq_1 (e _), q.eq_1 (e _), (he _).1] at p'
    exact ⟨fun h => p.unique h ▸ p', fun h => p'.unique h ▸ p⟩
  refine ⟨fun ⟨_, m, hN, hε, T, Λ, d, f, E⟩ => ⟨⟨Module.finrank ℚ K * D, fun p => dn p ▸ ⟨?_, fun z hz => ?_⟩⟩, m, hN, hε, T, Λ, d, f, fun s hs => (key hs _).1 (E s hs)⟩,
    fun ⟨_, m, hN, hε, T, Λ, d, f, E⟩ => ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, fun s hs => (key hs _).2 (E s hs)⟩⟩
  · obtain ⟨P, -, s, pos, i⟩ := s_GodementJacquet_St_fib ℚ K (e p)
    rw [show inductionToRat β (e p) = _ from i β, Multiset.card_sum, ← s, Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw => ?_
    simpa [Function.comp_def, Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, mul_comm] using Nat.mul_le_mul (Nat.le_mul_of_pos_left (w.asIdeal.inertiaDeg (𝓞 ℚ)) (pos w hw)) (r w).1
  · obtain ⟨w, f, f0, -, hw⟩ := B.growthK.of_mem_ind hz
    simpa [f0, pow_le_one_iff_of_nonneg] using (r w).2 _ hw

end eqn

theorem s_eqn : St_eqn := fun c => ⟨eqn.uniq c, ⟨⟨0, by simp⟩, by simp, one_pos, norm_one, 0, 1, differentiable_const _, by simp, by simp [eulerFactorPolynomial, ig]⟩, eqn.add, eqn.twist, eqn.star, eqn.down_iff⟩

end GeneralLinearForms.EpsilonFactors₂
