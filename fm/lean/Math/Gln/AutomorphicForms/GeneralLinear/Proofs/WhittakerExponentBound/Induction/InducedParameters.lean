import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Doubling.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UltrametricLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedParameterHeights
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity

theorem ht_pow {k : Type} [Field k] [NumberField k] {p : ℕ} {V : Finset (Pl k)} {fd : Pl k → ℕ} (h : OvP p V fd) (u : Pl k) (hu : u ∈ V) (z : ℂ) :
    ht u (z ^ fd u) = Real.log ‖z‖ / Real.log p := by
  obtain ⟨hf, hn⟩ := h.2.2 u hu
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast h.1.one_lt)
  have hf' : (fd u : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  unfold ht q
  rw [hn, norm_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, mul_div_mul_left _ _ hf']

theorem mem_ind {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (hup : NumberFieldPlaces.St_up) (b : Sys K) (u : Pl k) (y : ℂ)
    (hy : y ∈ (ind K b : Sys k) u) : ∃ w : Pl K, w.under (𝓞 k) = u ∧ y ^ w.asIdeal.inertiaDeg (𝓞 k) ∈ b w := by
  obtain ⟨S', hS'⟩ := (hup k K).1 {u}
  have hfin : {w : Pl K | w.under (𝓞 k) = u}.Finite :=
    S'.finite_toSet.subset fun w hw => Finset.mem_coe.2 ((hS' w).2 (Finset.mem_singleton.2 hw))
  unfold ind at hy
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hy
  obtain ⟨w, hw, hyw⟩ := Multiset.mem_sum.1 hy
  obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.1 hyw
  refine ⟨w, hfin.mem_toFinset.1 hw, ?_⟩
  rw [(Polynomial.mem_nthRoots ((hup k K).2.2 w).1).1 hyx]
  exact hx

end GeneralLinearForms.Proofs₂.InducedParameterHeights
