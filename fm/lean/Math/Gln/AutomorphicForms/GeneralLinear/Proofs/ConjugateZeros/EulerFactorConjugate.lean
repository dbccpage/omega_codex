import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorConjugation
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings

theorem conj_residueCard_cpow_conj {k : Type} [Field k] [NumberField k] (v : Pl k) (s : ℂ) : conj (qs v (conj s)) = qs v s := by
  unfold qs
  have h : ((q v : ℝ) : ℂ).arg ≠ Real.pi := by
    have h0 : (0 : ℝ) ≤ q v := by unfold q; positivity
    rw [Complex.arg_ofReal_of_nonneg h0]
    exact Real.pi_pos.ne
  have := Complex.cpow_conj ((q v : ℝ) : ℂ) (-(conj s)) h
  rw [Complex.conj_ofReal] at this
  rw [← this]
  simp

theorem eul_conj (t : Multiset ℂ) (X : ℂ) : conj (eulerFactorPolynomial t X) = eulerFactorPolynomial (t.map conj) (conj X) := by
  unfold eulerFactorPolynomial
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp

end GeneralLinearForms.Proofs₂.EulerFactorConjugation
