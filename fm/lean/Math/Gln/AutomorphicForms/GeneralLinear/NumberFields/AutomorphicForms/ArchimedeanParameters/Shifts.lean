import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.InductionToNumberField
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03

open NumberField Filter Complex RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem s_shifts : St_shifts := fun K _ _ γ μ => by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have pe (p : Nat.Primes) : ((p : ℕ) : 𝓞 ℚ) ∈ (e p).asIdeal := ((he p).2 p).1.2 dvd_rfl
  refine ⟨fun μ' ⟨a, α, ⟨c⟩, h⟩ ⟨a', α', ⟨c'⟩, h'⟩ => c.unique c' ((h.and h').mono fun p x => (x.1 _ (pe p)).trans (x.2 _ (pe p)).symm) a a',
    fun api wa ⟨a, T, C, ε, Λ, h1, h2, h3, h4, h5, h6⟩ => ⟨a, fun p => inductionToRat (lr γ) (e p), ⟨⟨0, by simp, T, √C, by positivity, ε, h2, Λ, h3, h5, h4, fun s hs => ?_⟩⟩, ?_⟩⟩
  · have p := Link.G.up (S₀ := ∅) (S := ∅) (a := lr γ) (s := s) (fun _ => by simp) ((Link.Y.all_iff fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹).2 (h6 s hs))
    have p := e.hasProd_iff.2 ((Link.Y.all_iff fun v => (eulerFactorPolynomial (inductionToRat (lr γ) v) (qs v s))⁻¹).1 p)
    refine ⟨_, by convert p using 2 with l; simp [eulerFactorPolynomial, qs, q, (he l).1, Multiset.prod_map_inv], ?_⟩
    have n1 : (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨τ, -, h⟩ := Multiset.mem_map.1 h
      rcases mul_eq_zero.1 h with h | h <;> (have := congrArg re h; simp at this; linarith)
    have n2 : (μ.map fun m => Gammaℝ (s + m)).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨m, hm, h⟩ := Multiset.mem_map.1 h
      exact Gammaℝ_ne_zero_of_re_pos (by have := a m hm; simp; linarith) h
    have n3 : ((√C : ℝ) : ℂ) ^ s = (C : ℂ) ^ (s / 2) := by
      rw [Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg h1.le]; congr 1; push_cast; ring
    have n4 : (C : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.2 (.inl (by exact_mod_cast h1.ne'))
    simp only [sub_right_comm s _ 1, n3, Multiset.prod_map_inv, Multiset.map_zero, Multiset.prod_zero]
    generalize (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod = X at *
    field_simp
  · obtain ⟨Y, hY, -⟩ := api.full γ wa
    have := (s_deg (dirichletMeanRulesImplication_holds s_chr) K).evP _ ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).down _ (hY.2.mono fun v => (api.sat Y γ hY).2 v _))
    filter_upwards [this] with p h v hv
    obtain ⟨l, rfl⟩ := e.surjective v
    obtain rfl : l = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 p.2).1 (((he l).2 p).1.1 hv))
    exact finsum_mem_congr rfl fun w hw => by rw [h _ hv w hw]

end GeneralLinearForms.Twisted
