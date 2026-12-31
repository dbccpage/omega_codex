import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.IsobaricSums

open NumberField Filter RamanujanSelberg Complex
open GeneralLinearForms.SatakeSystemBackground (Sys qs eulerFactorPolynomial Par)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has lr)
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.MainStatements₂.Riemann
variable {K : Type} [Field K] [NumberField K]

theorem pol_ne (T : Multiset ℝ) {s : ℂ} (hs : 2 < s.re) : (T.map fun u : ℝ => (s - u * I) * (s - 1 - u * I)).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨u, -, e⟩ := Multiset.mem_map.1 h
  rcases mul_eq_zero.1 e with e | e <;> have := congrArg re e <;> simp at this <;> linarith

theorem completed [RankinSelbergDefinitions.AdeleTopologyProperties K] {R} (su : IsobaricSumProperties K) (wh : Link.CompletedRiemannHypothesisSystems K) (pr : EpsilonFactors₂.Product K) (co : EpsilonFactors₂.Conductor K R) (fo : MainTheorems₃.FiniteOrder K) : Completed K := fun P => by
  obtain ⟨h, wa, hl⟩ := su.has P
  obtain ⟨-, rk, e, -⟩ := su.max P _ _ h .rfl
  obtain ⟨T, W⟩ := wh _ _ wa hl
  have po := su.pole P _ _ T .rfl W
  obtain ⟨-, μ, N, ε, Λ, m, s0, n0, e1, d, fe, z, eu⟩ := W
  obtain ⟨-, ⟨_, _, _, E₀⟩, pr⟩ := pr _ _ h
  have E : EpsilonFactors₂.HasFunctionalEquation q (lr P.roots) μ N ε := ⟨E₀.roots, s0, n0, e1, T, Λ, d, fe, fun s hs => eu s (one_lt_two.trans hs)⟩
  obtain ⟨k, hk, hN, hε⟩ := pr _ _ _ E
  simp only [(su.eps P _).1, (su.eps P _).2, rk, zpow_natCast] at hN hε
  have en := (fo _ wa ∅ 0 μ N ε T Λ ⟨n0, d, fe, _, fun s hs => (Link.Y.all_iff _).2 (eu s (one_lt_two.trans hs)), fun s hs => by
    rw [mul_div_cancel₀ _ (mul_ne_zero (by simp [n0.ne']) (pol_ne T hs))]; simp [SatakeSystemBackground.loc]⟩ (by simp) s0).1
  refine ⟨μ, T, Λ, ⟨⟨m, s0⟩, po, fun s hs => ?_, en, ⟨k, hk, hε ▸ fe⟩, z⟩, ?_⟩
  · have := eu s hs
    rwa [e, hN] at this
  · rintro μ' ⟨s0', T', N', ε', Λ', n0', e1', d', fe', -, eu'⟩
    obtain ⟨a, -, -, μ₀, ε₀, u, -⟩ := co _ _ h
    exact ((u _ _ _).1 ⟨E₀.roots, s0', n0', e1', T', Λ', d', fe', fun s hs => eu' s (one_lt_two.trans hs)⟩).1.trans ((u _ _ _).1 E).1.symm

theorem core (lv : CuspidalRepLevelProperties K) (su : IsobaricSumProperties K) (co : Completed K)
    (ru : Link.LFunctionPoles₂.Rules (K := K) IsWeaklyAutomorphic (fun a => ∃ (f : Form K) (S : Finset (Pl K)), Par f S a) Link.LFunctionPoles₂.Complete) : Riemann K := by
  have sat (π : CuspidalRep K) := (Sum.of_form lv π _).2 .rfl
  have par (π : CuspidalRep K) : ∃ (f : Form K) (S : Finset (Pl K)), Par f S π.roots := ⟨π.form, (eventually_cofinite.1 (sat π)).toFinset, fun v h => by simpa using h⟩
  refine ⟨fun P => ?_, fun π u h => ?_, fun π π' u => ?_⟩
  · obtain ⟨μ, T, Λ, c, -⟩ := co P
    obtain ⟨T', ⟨p, -, L, -, W⟩, -⟩ := ru.ex _ (su.has P).2.1
    obtain rfl : T = T' := Multiset.ext.2 fun u => (c.poles u).trans (su.pole P _ _ _ .rfl W u).symm
    exact ⟨μ, T, Λ, c, p.primes⟩
  · have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
    refine Multiset.countP_eq_zero.2 fun π' m k => ?_
    obtain rfl := Multiset.mem_singleton.1 m
    obtain ⟨v, a, b⟩ := (k.and (sat π')).exists
    have : (π'.roots v).card = π'.n := b.1
    rw [a, Multiset.card_singleton] at this
    omega
  · obtain ⟨T, ⟨-, wa, L, -, W⟩, c, o⟩ := ru.pairs _ _ (par π) (par π')
    rw [tensor, Sum.roots_single, Sum.roots_single, ← su.pole _ _ _ _ (su.ex _ wa) W u]
    split_ifs with h
    · exact le_antisymm ((Multiset.count_le_card u T).trans c) (Multiset.one_le_count_iff_mem.2 ((o u).2 h))
    · exact Multiset.count_eq_zero.2 fun m => h ((o u).1 m)

end GeneralLinearForms.MainStatements₂.Riemann

theorem GeneralLinearForms.MainStatements₂.s_riemann : GeneralLinearForms.MainStatements₂.St_riemann := fun S _ =>
  have x := GeneralLinearForms.MainTheorems₃.extras S.t
  have co : GeneralLinearForms.MainStatements₂.All GeneralLinearForms.MainStatements₂.Completed := fun K _ _ => have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact K
    GeneralLinearForms.MainStatements₂.Riemann.completed (S.sum K) ((GeneralLinearForms.MainTheorems₃.analytic S.t).riemann K).2.1 (x.1.2.product K).2.2 (S.par.conductor K) (x.2.completions K).2
  ⟨fun K _ _ => GeneralLinearForms.MainStatements₂.Riemann.core (S.level K) (S.sum K) (co K) ((GeneralLinearForms.Link.LFunctionPoles₂.final.2 S.t).2 K), co⟩
