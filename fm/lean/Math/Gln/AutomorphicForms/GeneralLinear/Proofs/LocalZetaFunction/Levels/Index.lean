import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.CosetIntegral
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelIndex₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem measurableSet_congruence_domain (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M N : (Ad k)ˣ) (T : Finset (Pl k)) : MeasurableSet {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} := by
  have e : {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} = (⋂ u, gv u ⁻¹' PrincipalCongruenceSubgroup₉ u n (pv u M.val)) ∩ ⋂ l ∈ T, gv l ⁻¹' PrincipalCongruenceSubgroup₉ l n (pv l N.val) := by
    ext y; simp [AdelicPrincipalCongruenceSet]
  rw [e]
  exact ((isClosed_iInter fun u => (GodementJacquetTestFunctions.kl_closed Bs u _).preimage (C.cont.2.2 u)).inter
    (isClosed_iInter fun l => isClosed_iInter fun _ => (GodementJacquetTestFunctions.kl_closed Bs l _).preimage (C.cont.2.2 l))).measurableSet

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef5 → GodementJacquet.AdicCompletionProperMeasure → St_idx := by
  intro hb hc unimodular₂ lcF k _ _ _ n T M N hcond
  clear hcond
  have Bs := hb k
  have C := hc k n
  have ri := (unimodular₂ k n).1
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun F _ => ?_⟩
    have e : {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ (∅ : Finset (Pl k)), gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} = AdelicPrincipalCongruenceSet n M := by ext y; simp
    rw [e]; simp
  | @insert l T' hl ih =>
    obtain ⟨κ, hκ, hI⟩ := ih
    have := (lcF k l).1
    obtain ⟨R, hR0, hR, hdec⟩ := reps Bs C l (pv l M.val) (pv l N.val) (N.isUnit.map (pv l)).ne_zero (ZonalSphericalFunction.isCompact_integralGL₈ C l)
    have hcp : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.2 hR0
    refine ⟨(R.card : ℝ)⁻¹ * κ, mul_pos (inv_pos.2 hcp) hκ, fun F hF => ?_⟩
    have e : {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l' ∈ insert l T', gv l' y ∈ PrincipalCongruenceSubgroup₉ l' n (pv l' N.val)} =
        {y | y ∈ {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l' ∈ T', gv l' y ∈ PrincipalCongruenceSubgroup₉ l' n (pv l' N.val)} ∧ gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} := by
      ext y
      simp only [Set.mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    have s1 := step C ri l (PrincipalCongruenceSubgroup₉ l n (pv l M.val)) (PrincipalCongruenceSubgroup₉ l n (pv l N.val)) (fun h hh => (KlS Bs C l _).inv_mem hh) R hR0 hR hdec
      {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l' ∈ T', gv l' y ∈ PrincipalCongruenceSubgroup₉ l' n (pv l' N.val)} (fun y hy => hy.1 l) (fun y hy h hh => ⟨fun u => ?_, fun l' hl' => ?_⟩)
      (by rw [← e]; exact measurableSet_congruence_domain Bs C M N _) F (hF l (Finset.mem_insert_self _ _))
    · rw [e, s1, hI F fun l' hl' => hF l' (Finset.mem_insert_of_mem hl')]
      push_cast; ring
    · by_cases hu : u = l
      · subst hu
        rw [map_mul, (C.jF u h).2.1]
        exact (KlS Bs C u _).mul_mem (hy.1 u) hh
      · rw [map_mul, (C.jF l h).2.2 u hu, mul_one]; exact hy.1 u
    · have hne : l' ≠ l := fun e' => hl (e' ▸ hl')
      rw [map_mul, (C.jF l h).2.2 l' hne, mul_one]; exact hy.2 l' hl'

end GeneralLinearForms.Proofs₂.LevelIndex₂
