import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterExtensionInjectivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Rx

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_sep → St_inj := by
  intro _ hbas hln hpsi hsep k k' _ _ _ _ _ X
  refine ⟨fun x y hxy => hsep k x fun ξ => ?_, fun t => ?_⟩
  · have e : X.ι (algebraMap k _ ξ * x) = algebraMap k' (Ad k') (algebraMap k k' ξ * y) := by
      rw [map_mul, X.alg, hxy, map_mul]
    rw [← X.hψ, e, ← map_mul]
    exact (hpsi k').2.2.2.1 _
  · have hd : Module.finrank ℚ k * Module.finrank k k' = Module.finrank ℚ k' := Module.finrank_mul_finrank ℚ k k'
    have hk : (Module.finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k)).ne'
    have hk2 : (Module.finrank k k' : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := k) (M := k')).ne'
    obtain ⟨-, h1, h2⟩ := (hln k).zr t
    obtain ⟨-, h1', h2'⟩ := (hln k').zr (Module.finrank k k' * t)
    apply Units.ext
    refine (hbas k').ext _ _ ?_ fun w => ?_
    · simp only [Ext.ιu, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [X.inf, h1, h1', AlgHom.commutes]
      congr 2
      rw [← hd]; push_cast; field_simp
    · simp only [Ext.ιu, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [X.fin w _ rfl, h2, h2', map_one]

end GeneralLinearForms.Proofs₂.CharacterExtensionInjectivity
