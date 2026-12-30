import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelEquivalence
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LevelIffLocalLevel := by
  intro _ hcmp _ _ _ _ _ k _ _ v n M φ
  have C := hcmp k n
  constructor
  · intro h κ hκ g
    refine h (finitePlaceEmbedding v κ) g ⟨?_, fun w hw => (C.jF v κ).2.2 w (by simpa using hw), fun w => ?_⟩
    · rw [(C.jF v κ).1]; simp
    · by_cases hw : w = v
      · subst hw; rw [(C.jF w κ).2.1]; exact hκ
      · rw [(C.jF v κ).2.2 w hw]
        exact ⟨(KO w n).one_mem, fun a b => by simp⟩
  · intro h y g hy
    obtain ⟨h1, h2, h3⟩ := hy
    have e : y = finitePlaceEmbedding v (gv v y) := by
      refine C.ext _ _ ?_ fun w => ?_
      · rw [(C.jF v _).1]
        have : (glInfiniteComponent y).val - 1 = 0 := norm_le_zero_iff.1 h1
        exact Units.ext (sub_eq_zero.1 this)
      · by_cases hw : w = v
        · subst hw; rw [(C.jF w _).2.1]
        · rw [(C.jF v _).2.2 w hw]; exact h2 w (by simpa using hw)
    rw [e]
    exact h _ (h3 v) g

end GeneralLinearForms.Proofs₂.LocalLevelEquivalence
