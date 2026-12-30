import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SlopeMoments

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

open WeightLc in
theorem c_weight (hp : PlaceOf t v) (P : St_parts t) : St_weight t := by
  refine ⟨fun φ φ' σ σ' θ θ' a a' b b' e => ?_, fun _ _ _ _ a a' => ⟨PartsLc.parts_add a a', flat_add, weight_add⟩, fun n φ σ a b => ?_⟩
  · obtain ⟨_, _, ⟨_, c, rfl⟩, ⟨_, d, rfl⟩, f⟩ := balance a b
    obtain ⟨_, _, ⟨_, c', rfl⟩, ⟨_, d', rfl⟩, f'⟩ := balance a' b'
    rw [graded_unique hp b c, graded_unique hp b' c', f, f', graded_unique hp d (e ▸ d'), e]
  · have e : flat σ 1 = n := (parts_one b).symm.trans (ParameterSlopeDecomposition.param_one a)
    have F : (weight '' {σ' | ∃ φ', Parts φ' σ' ∧ flat σ' = flat σ}).Finite :=
      ((Set.finite_Iic (n ^ 3)).image Nat.cast).subset fun _ ⟨_, ⟨_, c, d⟩, f⟩ => (bound c (d ▸ e)).imp fun _ g => ⟨g.1, g.2.symm.trans f⟩
    obtain ⟨_, ⟨σ', ⟨φ', c, d⟩, rfl⟩, f⟩ := Set.exists_max_image _ id F ⟨_, σ, ⟨φ, b, rfl⟩, rfl⟩
    refine ⟨φ', σ', ((s_slopes hp).1 n _).2 ⟨(parts_one c).trans (d ▸ e), ?_⟩, c, d, fun φ'' σ'' g h => f _ ⟨σ'', ⟨φ'', g, h.trans d⟩, rfl⟩⟩
    rw [c.2]
    exact Finset.sum_induction _ (Slopes · _) (fun _ _ => ParameterSlopeDecomposition.slopes_add) ParameterSlopeDecomposition.slopes_zero fun k _ =>
      slopes_mul ⟨_, P.spin k⟩ (((s_slopes hp).1 _ _).1 (c.1 k).2.choose_spec).2

end GeneralLinearForms.LocalBijection
