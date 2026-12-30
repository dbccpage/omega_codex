import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Metric Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaLocalNorms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

theorem nat_lt_one {k : Type} [Field k] [NumberField k] (hbas : AdeleComponentProperties k) (v : Pl k) (M : ℕ)
    (hM : (M : 𝓞 k) ∈ v.asIdeal) : ‖((M : ℕ) : v.adicCompletion k)‖ < 1 := by
  have hv : Valued.v ((M : ℕ) : v.adicCompletion k) < 1 := by
    have e : ((M : ℕ) : v.adicCompletion k) = algebraMap (𝓞 k) (v.adicCompletion k) (M : 𝓞 k) := by simp
    have hval : Valued.v (algebraMap k (v.adicCompletion k) (algebraMap (𝓞 k) k (M : 𝓞 k))) =
        v.valuation k (algebraMap (𝓞 k) k (M : 𝓞 k)) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 k) k (M : 𝓞 k))
    rw [e, IsScalarTower.algebraMap_apply (𝓞 k) k (v.adicCompletion k), hval]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem v (M : 𝓞 k)).2 hM
  have h := ((hbas.nrm v (1 : v.adicCompletion k)).2.2 ((M : ℕ) : v.adicCompletion k)).1
  simp only [map_one, norm_one] at h
  exact not_le.1 (fun h' => not_le.2 hv (h.1 h'))

theorem component_idele_ne_zero {k : Type} [Field k] [NumberField k] (v : Pl k) (x : (Ad k)ˣ) : pv v x.val ≠ 0 := by
  intro h
  have h' := congrArg (pv v) x.mul_inv
  rw [map_mul, h, zero_mul, map_one] at h'
  exact zero_ne_one h'

end GeneralLinearForms.Proofs₂.MatrixZetaLocalNorms
