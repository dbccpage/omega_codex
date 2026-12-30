import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.QuadraticCharacterFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top LocalInverseRoots GeneralLinearForms.Local.PlaceOfEmbedding₆
open WhittakerExponentBound (ind)

theorem s_lrInd : St_lrInd := fun K _ _ E _ _ _ f S c h wa => by
  have := s_Ra_adelesLocallyCompact E
  have := s_Ra_adelesLocallyCompact K
  have ev : ∀ᶠ w in cofinite, Sat w f.φ (c w) := S.eventually_cofinite_notMem.mono h
  have ei : Eigen f := ev.mono fun w s => ⟨_, s⟩
  obtain ⟨Y, hY⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K).toI _ wa
  have hs : Has Y (ind E c) := ⟨(s_ExactTransfers_St_c1F K E f Y ⟨c, ev, hY⟩).1, hY⟩
  choose o β ho p _ using fun w => form (v := w) ei
  obtain rfl : lr c = β := funext fun w => eq ⟨⟨1, fun _ => f, 0⟩, fun _ => o w,
    ⟨fun _ => rfl, ev.mono fun u s => (sat_iff fun _ => rfl).2 ⟨fun _ => c u, fun _ => s, by simp⟩⟩, fun _ => ho w, by simpa using p w⟩
  funext v
  choose o' ho' using fun i => s_WhittakerRays_St_o0 K v _ (eigen hs i)
  refine eq ⟨Y, o', hs, ho', fun z => ?_⟩
  obtain ⟨T, hT, -⟩ := s_GodementJacquet_St_fib K E v
  have hT : {w : Pl E | w.under (𝓞 K) = v} = T := Set.ext fun w => (hT w).symm
  have key := s_SolubleTowerLemmas_St_indT K E v f Y o o' ei ⟨c, ev, hY⟩ (fun w _ => ho w) ho' z
  have ct : ∀ w ∈ T, ((((lr c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))).count z : ℕ) : ℤ) =
      if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o w (z ^ w.asIdeal.inertiaDeg (𝓞 K)) else 0 := fun w hw => by
    obtain ⟨h0, hq⟩ := (numberFieldPlaces_aux_holds K E).2.2 w
    rw [Proofs₂.ExactTransfers_c1F.cnt _ h0 _ _ (by simpa using p w 0), p, hq, show w.under (𝓞 K) = v from hT.ge hw, norm_pow, pow_right_comm]
    simp only [pow_ne_zero_iff h0.ne', pow_lt_pow_iff_left₀ (sq_nonneg ‖z‖) (zero_le_two.trans ((numberFieldPlaces_residueCard_holds K).1 v)) h0.ne']
  simp only [ind, hT, finsum_mem_coe_finset] at key ⊢
  rw [Multiset.count_sum', Nat.cast_sum, Finset.sum_congr rfl ct]
  split_ifs with hz
  · simpa [hs.1 _] using (key hz.1).symm
  · simp

theorem EmbeddingsMatchPlaces₂.lr_leg (li : St_lrInd) {K : Type} [Field K] [NumberField K] {v : Pl K} {a b : 𝓞 K} (ha : a ∈ v.asIdeal) (ha' : a ∉ v.asIdeal ^ 2) (hb : b ∈ v.asIdeal)
    (A : ∀ (K : Type) [Field K] [NumberField K], LocalRootRules K) (w1 : IsWeaklyAutomorphic (ch 1 : Sys K)) (w2 : IsWeaklyAutomorphic (ch (leg (b ^ 2 - 4 * a)))) :
    lr (ch (leg (b ^ 2 - 4 * a))) v = 0 := by
  have ns := not_square ha ha' hb
  set d := b ^ 2 - 4 * a
  have : Fact (∀ r : K, r ^ 2 ≠ d + 0 * r) := ⟨fun r h => ns ⟨r, by linear_combination -h⟩⟩
  let E := QuadraticAlgebra K d 0
  have : NumberField E := .of_module_finite K E
  have r : Module.finrank K E = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have h : (QuadraticAlgebra.omega : E) ^ 2 = algebraMap K E d := by rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp [E]
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement K (2 * d) (mul_ne_zero two_ne_zero fun h => ns (by simp [h]))
  have e : ind E (ch 1) =ᶠ[cofinite] ch 1 + ch (leg d) := T.eventually_cofinite_notMem.mono fun u hu => by
    rcases number_field_places_sqrt_statement K E d _ r h ns T (fun u => (hT u).2) u hu with ⟨x, y⟩ | ⟨x, y⟩
    · simpa [ch, x] using! Proofs₂.QuadraticCharacterExistence.ind_split u y
    · simpa [ch, x] using! Proofs₂.QuadraticCharacterExistence.ind_inert u y
  obtain ⟨g, hg⟩ := (s_chr E).one
  have W := cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K
  have w : IsWeaklyAutomorphic (ind E (ch 1) : Sys K) := W.congr _ _ (by simpa using W.sum (Fin 2) .univ ![ch 1, ch (leg d)] (by simp [Fin.forall_fin_two, w1, w2])) e.symm
  have c := (card_ind ha ha' hb h).2
  rw [← lr_one (A E), ← li K E g _ (ch 1) hg w, (A K).congr _ _ e, (A K).add.2 _ _ w1 w2, lr_one (A K), r, Pi.add_apply, Multiset.card_add, ch, Multiset.card_singleton] at c
  exact Multiset.card_eq_zero.1 (by omega)

end GeneralLinearForms.GoodFieldModel
