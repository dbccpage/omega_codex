import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter Complex RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has lr LocalRootRules)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Analytic
variable {K : Type} [Field K] [NumberField K]

theorem eqn_iff {ι : Type} {Q : ι → ℝ} {β μ N ε} : HasEquation Q β μ N ε ↔ EpsilonFactors₂.HasFunctionalEquation Q β μ N ε :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem down_congr {β β' : Sys K} (h : β =ᶠ[cofinite] β') : EpsilonFactors₂.down β =ᶠ[cofinite] EpsilonFactors₂.down β' := by
  obtain ⟨e, he⟩ := Main.Top.rational_places_aux_one
  have dn (β : Sys K) (p) : EpsilonFactors₂.down β p = LanglandsGroupStatements.inductionToRat β (e p) := by
    rw [EpsilonFactors₂.down, show {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} from Set.ext <| e.surjective.forall.2 fun l => by
      rw [Set.mem_ofPred, ((he l).2 p).1, Nat.prime_dvd_prime_iff_eq l.2 p.2, Set.mem_singleton_iff, e.apply_eq_iff_eq, Nat.Primes.coe_nat_inj], finsum_mem_singleton]
  filter_upwards [e.injective.tendsto_cofinite.eventually (Extension.up (K := ℚ) h)] with p k
  rw [dn, dn]
  exact finsum_mem_congr rfl fun w x => by rw [(k w x).2]

theorem uniq {β β' : Sys K} {μ μ' N N' ε ε'} (h : EpsilonFactors₂.HasFunctionalEquation q β μ N ε) (h' : EpsilonFactors₂.HasFunctionalEquation q β' μ' N' ε') (e : β =ᶠ[cofinite] β') : μ = μ' ∧ N = N' ∧ ε = ε' :=
  (EpsilonFactors₂.eqnApi.uniq ((EpsilonFactors₂.eqnApi.down K _ _ _ _ h.roots).1 h) ((EpsilonFactors₂.eqnApi.down K _ _ _ _ h'.roots).1 h') (down_congr e)).2

theorem star {β : Sys K} {μ N ε} (h : EpsilonFactors₂.HasFunctionalEquation q β μ N ε) : EpsilonFactors₂.HasFunctionalEquation q (fun p => (β p).map conj) (μ.map conj) N (conj ε) := by
  obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, e⟩ := h
  have g (z : ℂ) : conj (Gammaℝ z) = Gammaℝ (conj z) := by
    simp [Gammaℝ, EpsilonFactors₂.eqn.conj_rpow Real.pi_pos.le, ← Gamma_conj, map_ofNat]
  refine ⟨⟨D, by simpa using r⟩, by simpa using m, hN, by simpa using hε, T.map (-·), fun s => conj (Λ (conj s)), LanglandsGroupStatements.st_diff d, fun s => by beta_reduce; rw [f]; simp, fun s hs => ?_⟩
  convert (e (conj s) hs).map conj continuous_conj using 1
  · funext p
    simp only [eulerFactorPolynomial, q, Function.comp, map_inv₀, map_multiset_prod, Multiset.map_map, map_sub, map_mul, map_one, EpsilonFactors₂.eqn.conj_rpow (Nat.cast_nonneg _), map_neg, conj_conj]
  · simp [SelbergMembership.ig, map_multiset_prod, EpsilonFactors₂.eqn.conj_rpow hN.le, g, map_ofNat]

section
variable (k : GoodField₂.GoodFieldProperties K)
include k

theorem lr_eq (P : Isobaric K) : lr P.roots = P.roots := (k.sum.max P _ _ (k.sum.has P).1 .rfl).2.2.1

theorem norm_root [RankinSelbergDefinitions.AdeleTopologyProperties K] (l : EpsilonFactors₂.Local K) (P : Isobaric K) (v) : ‖P.rootNumber v‖ = 1 := by
  refine Multiset.prod_induction (fun z : ℂ => ‖z‖ = 1) _ (fun a b x y => by rw [norm_mul, x, y, mul_one]) norm_one fun z hz => ?_
  obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ((l π.form v (Lifts.eigen k.sum k.level π) _ _ _).2 ⟨rfl, (k.level.data π v).symm⟩).2.1

theorem level_eq [RankinSelbergDefinitions.AdeleTopologyProperties K] (pr : EpsilonFactors₂.Product K) (P : Isobaric K) : ∃ μ ε, EpsilonFactors₂.HasFunctionalEquation q P.roots μ P.level ε := by
  obtain ⟨-, ⟨μ, N, ε, E⟩, pr⟩ := pr _ _ (k.sum.has P).1
  obtain ⟨-, -, hN, -⟩ := pr _ _ _ E
  simp only [(k.sum.eps P _).1, Extension.rank k.sum, zpow_natCast] at hN
  rw [lr_eq k, hN] at E
  exact ⟨μ, ε, E⟩

theorem eqn [RankinSelbergDefinitions.AdeleTopologyProperties K] (l : EpsilonFactors₂.Local K) (pr : EpsilonFactors₂.Product K) {P : Isobaric K} {μ T Λ} (c : IsCompletion P μ T Λ) :
    ∃ ε, (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ EpsilonFactors₂.HasFunctionalEquation q P.roots μ P.level ε := by
  obtain ⟨_, _, E⟩ := level_eq k pr P
  obtain ⟨j, -, f⟩ := c.equation
  refine ⟨_, f, E.roots, c.shifts.2, E.pos, ?_, T, Λ, c.entire.1, f, fun s hs => c.euler s (one_lt_two.trans hs)⟩
  rw [norm_mul, norm_zpow, norm_I, _root_.one_zpow, one_mul]
  exact finprod_induction (fun z : ℂ => ‖z‖ = 1) norm_one (fun a b x y => by rw [norm_mul, x, y, mul_one]) (norm_root k l P)

theorem equation [RankinSelbergDefinitions.AdeleTopologyProperties K] (l : EpsilonFactors₂.Local K) (pr : EpsilonFactors₂.Product K) (P : Isobaric K) (μ T Λ) (c : IsCompletion P μ T Λ) : ∃ ε, (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
    (∀ μ' N ε', HasEquation q P.roots μ' N ε' ↔ μ' = μ ∧ N = P.level ∧ ε' = ε) ∧ (dual P = P → μ.map conj = μ ∧ (ε = 1 ∨ ε = -1)) := by
  obtain ⟨ε, f, E⟩ := eqn k l pr c
  refine ⟨ε, f, fun μ' N ε' => ⟨fun h => uniq (eqn_iff.1 h) E .rfl, fun ⟨a, b, c⟩ => a ▸ b ▸ c ▸ eqn_iff.2 E⟩, fun d => ?_⟩
  obtain ⟨a, -, b⟩ := uniq (star E) E ((Extension.ae k.sum P).mono fun v h => by have := (k.lifts.of_dual P v _ h).2; rw [d] at this; exact this.symm)
  refine ⟨a, mul_self_eq_one_iff.1 ?_⟩
  nth_rw 2 [← b]
  rw [mul_conj', E.norm]; simp

theorem card_exponents (w : CompletedRiemannHypothesisForms K) (P : Isobaric K) (τ) : (P.exponents τ).card = P.rank := by
  rw [Isobaric.exponents, Multiset.card_bind, Isobaric.rank]
  refine congrArg _ (Multiset.map_congr rfl fun π _ => ?_)
  have s := (Sum.of_form k.level π _).2 .rfl
  obtain ⟨L, -, -, h, -⟩ := w π.form (eventually_cofinite.1 s).toFinset π.roots fun v h => by simpa using h
  exact (congrArg _ ((h τ).2 _ (k.form.inf π τ))).trans (h τ).1

omit k in
theorem off {a : Sys K} (b : ∀ v, ∀ z ∈ a v, ‖z‖ ≤ 1) (S : Finset (Pl K)) {s x : ℂ} (hs : 0 < s.re) (e : HasProd (fun v => (eulerFactorPolynomial (a v) (qs v s))⁻¹) x) :
    HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (x * ∏ v ∈ S, eulerFactorPolynomial (a v) (qs v s)) := by
  have n (v) : eulerFactorPolynomial (a v) (qs v s) ≠ 0 := by simpa using G.prod_eulerFactor_ne_zero (S := {v}) (fun v _ => b v) hs
  refine (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => (eulerFactorPolynomial (a v) (qs v s))⁻¹)).2 ?_
  convert e.mul (hasProd_prod_of_ne_finset_one (s := S) (f := fun v => if v ∈ S then eulerFactorPolynomial (a v) (qs v s) else 1) fun p hp => ite_eq_right hp) using 2 with v
  · by_cases h : v ∈ S <;> simp [h, n]
  · simp

theorem completion [RankinSelbergDefinitions.AdeleTopologyProperties K] (l : EpsilonFactors₂.Local K) (pr : EpsilonFactors₂.Product K) (w : CompletedRiemannHypothesisForms K) (P : Isobaric K) (μ T Λ) (c : IsCompletion P μ T Λ) :
    μ.card = Module.finrank ℚ K * P.rank ∧ ∃ ε, ∀ S, IsCompletionOff S P.roots P.roots μ P.level ε T Λ := by
  obtain ⟨ε, f, E⟩ := eqn k l pr c
  obtain ⟨D, r⟩ := E.roots
  refine ⟨?_, ε, fun S => ⟨E.pos, c.entire.1, f, _, fun s hs => off (fun v z h => ((r v).2 z h).2) S (two_pos.trans hs) (c.euler s (one_lt_two.trans hs)), fun s hs => ?_⟩⟩
  · have := congrArg Multiset.card c.shifts.1
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_sum, card_exponents k w, Finset.sum_const, Finset.card_univ, Embeddings.card, smul_eq_mul] at this
    omega
  · rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (G.pow_ne E.pos _) (Riemann.pol_ne T hs)), loc]; ring

theorem critical [RankinSelbergDefinitions.AdeleTopologyProperties K] (l : EpsilonFactors₂.Local K) (pr : EpsilonFactors₂.Product K) (P : Isobaric K) (T : Multiset ℝ) (h : ∀ u, T.count u = P.isobaricPoleOrder u) (S) : Critical S P.roots T := by
  obtain ⟨μ, T', Λ, c, -⟩ := k.completed P
  obtain rfl : T = T' := Multiset.ext.2 fun u => (h u).trans (c.poles u).symm
  obtain ⟨ε, f, E⟩ := eqn k l pr c
  obtain ⟨D, r⟩ := E.roots
  have b := fun v z h => ((r v).2 z h).2
  have d1 := c.entire.1.mul (G.loc_diff S P.roots μ)
  have d2 := (G.pow_diff E.pos).mul (G.differentiable_imaginaryAxisPolynomial T)
  have n {s : ℂ} (hs : 0 < s.re) := mul_ne_zero (G.pow_ne E.pos (s / 2)) (G.imaginaryAxisPolynomial_ne_zero T hs.ne')
  refine ⟨_ / _, fun s => (d1.analyticAt s).meromorphicAt.div (d2.analyticAt s).meromorphicAt, d1.differentiableOn.div d2.differentiableOn fun s hs => n hs, fun s hs z => c.zeros s ?_, fun s hs => ?_⟩
  · exact (mul_eq_zero.1 ((div_eq_zero_iff.1 z).resolve_right (n hs))).resolve_right
      (mul_ne_zero (G.prod_eulerFactor_ne_zero (fun v _ => b v) hs) (Proofs₂.SelbergMembership_one.invGammaProd_ne_zero_of_re_pos μ c.shifts.2 s hs))
  · convert off b S (one_pos.trans hs) (c.euler s hs) using 1
    simp only [Pi.div_apply, Pi.mul_apply, loc, Multiset.prod_map_mul, G.imaginaryAxisPolynomial]
    ring

theorem zeros (w : CompletedRiemannHypothesisSystems K) (z : MainTheorems₃.ZerosOfCompletions K) (P : Isobaric K) (S β μ N ε T Λ) (c : IsCompletionOff S P.roots β μ N ε T Λ) : (∀ u, P.isobaricPoleOrder u ≤ T.count u) ∧
    ∀ s, Λ s = 0 → s.re = 1 / 2 ∨ ∃ u : ℝ, P.isobaricPoleOrder u < T.count u ∧ (s = u * I ∨ s = 1 + u * I) := by
  obtain ⟨T₀, W⟩ := w _ _ (k.sum.has P).2.1 (k.sum.has P).2.2
  have po := k.sum.pole P _ _ _ .rfl W
  obtain ⟨a, b⟩ := (z _ _ _ W).2 S β μ N ε T Λ ((lr_eq k P).symm ▸ c)
  refine ⟨fun u => po u ▸ Multiset.count_le_of_le u a, fun s h => (b s h).imp_right fun ⟨u, x, y⟩ => ⟨u, ?_, y⟩⟩
  rw [← po]
  exact Multiset.mem_sub.1 x

theorem degree [RankinSelbergDefinitions.AdeleTopologyProperties K] (l : EpsilonFactors₂.Local K) (api : LocalRootRules K) {R} (pl : ∀ v : Pl K, ∃ p t, Local.PlaceOf (p := p) t v) (i : MainTheorems₃.IntegralConductor K R) (P : Isobaric K) (v) :
    (P.roots v).card ≤ P.rank ∧ P.rank ≤ P.conductor v + (P.roots v).card ∧
    ((P.roots v).card = P.rank → (∀ z ∈ P.roots v, ‖z‖ = 1) → P.conductor v = 0) ∧ ‖P.rootNumber v‖ = 1 := by
  obtain ⟨Y, h, f⟩ := api.full _ (k.sum.has P).2.1
  obtain ⟨-, r, e, m⟩ := k.sum.max P Y _ h .rfl
  rw [e, r] at f
  obtain ⟨a, c, x, -⟩ := i _ _ (k.sum.has P).1
  obtain ⟨p, t, o⟩ := pl v
  obtain ⟨-, s, -, x⟩ := x p t v o
  have := c v
  rw [(k.sum.eps P v).1] at this
  rw [e, Extension.rank k.sum] at x
  exact ⟨(f v).1, by omega, fun x y => (m v _ ((f v).2 x y)).1, norm_root k l P v⟩

theorem level [RankinSelbergDefinitions.AdeleTopologyProperties K] (pr : EpsilonFactors₂.Product K) {R} (i : MainTheorems₃.IntegralConductor K R) (P : Isobaric K) : ∃ m : ℕ, 0 < m ∧ P.level = m := by
  obtain ⟨μ, ε, E⟩ := level_eq k pr P
  obtain ⟨a, -, -, x⟩ := i _ _ (k.sum.has P).1
  have := x μ _ ε ((lr_eq k P).symm ▸ E)
  exact ⟨_, Nat.cast_pos.1 (this ▸ E.pos), this⟩
end

theorem all {S : Finset (Pl K)} {a} (h : Link.AllCompletions S a) : AllCompletions S a := fun β μ N ε Λ ⟨n, d, f, L, e, x⟩ =>
  h β μ N ε L Λ n e d f fun s hs => by simpa using x s hs

theorem grand (h : Link.Grand K) : Grand K := fun s f m r S U p =>
  have ⟨x, y, z⟩ := h s f m r S U p
  ⟨x, all y, z⟩

end GeneralLinearForms.MainStatements₂.Analytic
