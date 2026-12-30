import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.SatakePointCounts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Complex
open GeneralLinearForms.Link
open scoped ComplexConjugate

namespace GeneralLinearForms.MainStatements₂.Varieties

theorem weakly [Footing] : AllVarieties fun a => LanglandsGroupStatements.IsWeaklyAutomorphic fun v : Pl ℚ => a (Ideal.absNorm v.asIdeal) := by
  obtain ⟨L, _, _, Θ, Z, N, hE, hA, h⟩ := V.holds
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  exact V.AllVarieties.mono h fun a r => ((Footing.fields.1.2.2.2.2 ℚ goodOf.good.1).1.covers.2.1 L Θ hE _).1 (r.represents (FiniteCoverTheory.Main.setting.labels hE hA hι ℚ).1.some)

theorem eqn [Footing] {P : Isobaric ℚ} {μ T Λ} (c : IsCompletion P μ T Λ) : ∃ ε, (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ EpsilonFactors₂.HasFunctionalEquation q P.roots μ P.level ε := by
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  have su := (GoodField₂.formProperties_of_good goodOf.good.1).sum
  obtain ⟨h, -⟩ := su.has P
  obtain ⟨-, rk, e, -⟩ := su.max P _ _ h .rfl
  obtain ⟨-, ⟨_, _, _, E₀⟩, pr⟩ := (Footing.fields.1.2.2.2.2 ℚ goodOf.good.1).2.product.2.2 _ _ h
  obtain ⟨k₀, -, hN, hε⟩ := pr _ _ _ E₀
  simp only [(su.eps P _).1, (su.eps P _).2, rk, zpow_natCast] at hN hε
  obtain ⟨k, -, fe⟩ := c.equation
  refine ⟨_, fe, e ▸ E₀.roots, c.shifts.2, (hN ▸ E₀.pos :), ?_, T, Λ, c.entire.1, fe, fun s hs => c.euler s (one_lt_two.trans hs)⟩
  simpa [hε] using E₀.norm

theorem hasseWeil_of [Footing] {i : ℕ} {α : ℕ → ℕ → Multiset ℂ} (w : LanglandsGroupStatements.IsWeaklyAutomorphic fun v : Pl ℚ => normalised α i (Ideal.absNorm v.asIdeal)) (s : EpsilonFactors₂.HasSign (normalised α i)) :
    HasseWeil i (α i) := by
  have r := (GoodField₂.formProperties_of_good goodOf.good.1).sum.ex _ w
  generalize ofRoots (K := ℚ) _ = P at r
  obtain ⟨β, μ, ε, d, c, F, -, sg, -, u⟩ := s
  obtain ⟨e, he⟩ := Main.Top.rational_places_aux_one
  refine ⟨P, r.mono fun v r p hp => ?_, ((goodOf.fields ℚ goodOf.good.1).riemann.completion _).imp fun _ => .imp fun _ => .imp fun _ => And.left, ε, sg, fun μ' T Λ k => ?_⟩
  · obtain rfl : Ideal.absNorm v.asIdeal = p := by unfold q at hp; exact_mod_cast hp
    exact r
  · obtain ⟨ε', fe, ⟨D, ro⟩, sh, po, no, T', Λ', di, fe', eu⟩ := eqn k
    have qe (p) : q (e p) = (p : ℕ) := by rw [q, (he p).1]
    refine ((u (fun p => P.roots (e p)) μ' _ ε' ((e.injective.tendsto_cofinite.eventually r).mono fun p r => r.trans (congrArg (normalised α i) (he p).1))).1
      ⟨⟨D, fun p => ro _⟩, sh, po, no, T', Λ', di, fe', fun s hs => ?_⟩).2.2.2 ▸ fe
    simpa only [Function.comp_def, qe] using e.hasProd_iff.2 (eu s hs)

theorem hasseWeil [Footing] {K : Type} [Field K] [NumberField K] (X : Variety K) : (∃ N α, CountsOver X N α) ∧ ∀ N α, CountsOver X N α → ∀ i ≤ 2 * X.d, HasseWeil i (α i) :=
  have w := W.all W.s_res weakly K _ _ _ (Var.smooth X)
  ⟨w.1, fun N α c i l => hasseWeil_of (w.2 N α c i l) ((EpsilonFactors₂.joinSign.2 K _ _ _ (Var.smooth X)).2 N α c i l)⟩

theorem free [Footing] : Free := ⟨fun K _ _ => ⟨weil, hodgeTheorem, fun X ℓ _ => (Reciprocity.ArithmeticRepresentations₂.cohomologies K ℓ _ _ _ (Var.smooth X)).1, inDegree, fun _ _ _ _ => geometric, hasseWeil, law⟩⟩

end GeneralLinearForms.MainStatements₂.Varieties
