import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.UnramifiedInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mem_d1 (hb : AdeleComponentProperties k) (S T : Finset (Pl k)) (M N : (Ad k)ˣ) (hMd : ∀ u ∉ S ∪ T, ‖pv u M.val‖ = 1) (hlv : ∀ l ∈ T, ‖pv l N.val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ ≤ 1)
    (y : G k n) (hy : y ∈ IntegralAwayFrom (S ∪ T)) :
    ((∀ u ∈ S, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)) ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)) ↔ y ∈ {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u => ?_, h2⟩
    by_cases hS : u ∈ S
    · exact h1 u hS
    · by_cases hT : u ∈ T
      · exact kl_mono u _ _ (hlv u hT).1 _ (h2 u hT)
      · have hu : u ∉ S ∪ T := fun h => (Finset.mem_union.1 h).elim hS hT
        exact maximalCompact_le_congruenceSubgroup_of_norm_eq_one hb u _ (hMd u hu) _ (hy u hu)
  · rintro ⟨h1, h2⟩
    exact ⟨fun u _ => h1 u, h2⟩

theorem step5 [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hc : St_cmp) (hP : CharacterTrivialOnUnitIdeles) (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (hd : Disjoint S T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1)
    (hMd : ∀ u ∉ S ∪ T, ‖pv u M.val‖ = 1) (hlv : ∀ l ∈ T, ‖pv l N.val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ ≤ 1)
    (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ζ : ℂ) (hχ : IsChar χ) (htr : IsTrivialAtInfinityAndOn₂ (S.erase v) χ) (hav : IsUnramifiedWithValueAt χ v ζ) (hun : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u))
    (b : (Fin (n * n) → EE k) → ℂ) (Pj : G k n → ℂ) (w : ℂ) :
    ∫ y in IntegralAwayFrom (S ∪ T), (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ S ∪ T, PsW v T M N χ (IK v (pv v M.val)) u (mg u y)) * (Pj y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
      ∫ y in {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)}, b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Pj y * exp (w * lnd y) ∂Measure.haar := by
  have hsub : {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} ⊆ IntegralAwayFrom (S ∪ T) := fun y hy u _ => (hy.1 u).1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (integrationDomain_measurableSet hb (hc k n) _) hsub (fun y hy => by
    rw [prod_eval hb v S T hv hd M N hM χ y, if_neg (fun h => hy.2 ((mem_d1 hb S T M N hMd hlv y hy.1).1 h))]; simp)]
  refine setIntegral_congr_fun (d1_meas hb (hc k n) T M N) fun y hy => ?_
  show (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u ∈ S ∪ T, PsW v T M N χ (IK v (pv v M.val)) u (mg u y)) * (Pj y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) = _
  rw [prod_eval hb v S T hv hd M N hM χ y, if_pos ((mem_d1 hb S T M N hMd hlv y (hsub hy)).2 hy)]
  have h1 := chi_one hb hc hP v S T χ e ζ hχ htr hav hun y (fun u _ => (hy.1 u).1)
  linear_combination (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Pj y * exp (w * lnd y)) * h1

end GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
