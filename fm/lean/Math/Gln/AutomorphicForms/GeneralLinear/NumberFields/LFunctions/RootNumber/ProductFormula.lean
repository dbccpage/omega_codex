import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Inductivity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.InductionToNumberField

open NumberField Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top ind

theorem numberFieldRootNumberProductStep_holds : NumberFieldRootNumberProductStep := fun _ z K _ _ _ _ A Q lri pq ind Y γ h => by
  have toQ {γ : Sys K} (wa : IsWeaklyAutomorphic γ) {μ N ε} (e : HasFunctionalEquation q (lr γ) μ N ε) : ∃ F, Has F (inductionToRat γ) ∧ ∃ k : ℤ, μ.sum.re = k ∧ N = ∏ᶠ w, q w ^ cond F w ∧ ε = I ^ k * ∏ᶠ w, root F w := by
    obtain ⟨F, hF⟩ := LocalInverseRoots.has (lri γ wa).1
    obtain ⟨-, ⟨_, _, _, x⟩, p⟩ := pq F _ hF
    obtain ⟨-, m, hN, hε, T, Λ, d, f, E⟩ := e
    exact ⟨F, hF, by simpa [discr_rat] using p μ N ε ⟨x.roots, m, hN, hε, T, Λ, d, f, fun s hs =>
      (lri γ wa).2 ▸ (Link.Y.all_iff _).1 (G.up (S := ∅) (fun _ => by simp) ((Link.Y.all_iff fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹).2 (E s hs)))⟩⟩
  obtain ⟨d, D, d0⟩ := A.2.1.dif
  have ev : ∀ᶠ v in cofinite, cond Y v = 0 ∧ root Y v = 1 := (h.2.and d0).mono fun v ⟨⟨b, hb, _⟩, e⟩ => by
    simp [cond, root, fun i => A.2.2.1 _ v _ d (LocalInverseRoots.eigen h i) (hb i) D, e]
  refine ⟨ev, A.1.2.2 γ (LocalInverseRoots.wa A.1.1 h), fun μ N ε e => ?_⟩
  obtain ⟨F, hF, k, hk, rfl, rfl⟩ := toQ (LocalInverseRoots.wa A.1.1 h) e
  obtain ⟨U, hU, -, -, -, u⟩ := triv A
  obtain ⟨ν, e, hν⟩ := z K
  obtain ⟨F₀, h₀, r, hr, dN, dε⟩ := toQ (LocalInverseRoots.wa A.1.1 hU) ((funext fun v => (LocalInverseRoots.sat A.1.1 hU (u v)).1 : lr (ch 1) = ch 1).symm ▸ e)
  obtain rfl : r = InfinitePlace.nrComplexPlaces K := by exact_mod_cast hr.symm.trans hν
  have x := ((pq F _ hF).1.and (pq F₀ _ h₀).1).and ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).down _ ev)
  obtain ⟨S₀, x'⟩ := (eventually_cofinite.1 x).exists_finset_coe
  have x w (hw : w ∉ S₀) := not_not.1 (mt (Set.ext_iff.1 x' w).2 hw)
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ K).1 S₀
  have y v (hv : v ∉ S) := (x _ (mt (o v).2 hv)).2 v rfl
  have fin {ι M : Type} [CommMonoid M] (S : Finset ι) {φ : ι → M} (h : ∀ v ∉ S, φ v = 1) : ∏ᶠ v, φ v = ∏ v ∈ S, φ v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v => not_imp_comm.1 (h v)
  have fb w (hw : w ∈ S₀) : {v : Pl K | v.under (𝓞 ℚ) = w} = ↑(S.filter fun v => v.under (𝓞 ℚ) = w) := Set.ext fun v => by simpa [o _] using fun h : v.under (𝓞 ℚ) = w => h ▸ hw
  refine ⟨k, hk, ?_, ?_⟩
  · rw [dN, fin S₀ fun w hw => by simp [x w hw], fin S₀ fun w hw => by simp [x w hw], fin S fun v hv => by simp [y v hv], ← Finset.prod_fiberwise_of_maps_to fun v => (o v).1,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have q0 := (two_pos.trans_le ((numberFieldPlaces_residueCard_holds ℚ).1 w)).ne'
    rw [sub_eq_iff_eq_add'.1 (ind Y γ F F₀ h hF h₀ w).1.symm, fb w hw, finsum_mem_coe_finset, zpow_add₀ q0, zpow_finset_sum₆ q0, zpow_mul', zpow_natCast]
    refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
    rw [((numberFieldPlaces_aux_holds ℚ K).2.2 v).2, (Finset.mem_filter.1 hv).2, ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).deg v).1, zpow_mul, zpow_natCast]
  · rw [fin S₀ fun w hw => (x w hw).1.2.2] at dε
    rw [fin S₀ fun w hw => (x w hw).1.1.2, fin S fun v hv => (y v hv).2, ← Finset.prod_fiberwise_of_maps_to fun v => (o v).1,
      Finset.prod_congr rfl fun w hw => (finprod_mem_coe_finset _ _).symm.trans (fb w hw ▸ (ind Y γ F F₀ h hF h₀ w).2),
      Finset.prod_div_distrib, Finset.prod_pow, zpow_sub₀ I_ne_zero, zpow_mul', zpow_natCast _ Y.rank, div_mul_div_comm, ← mul_pow, ← dε, one_pow, div_one]

end GeneralLinearForms.EpsilonFactors₂
