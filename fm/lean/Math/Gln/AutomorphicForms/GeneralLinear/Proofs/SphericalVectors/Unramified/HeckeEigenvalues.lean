import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Unramified.InducingCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedHeckeEigenvalues
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → SymmetricFunctions.St_cos → St_S → St_heS := by
  intro hbas _ _ _ _ _ hcmp _ _ _ _ _ _ _ _ _ _ _ _ hcos hS k _ _ v n i ϖ hϖ hi β hβ g
  obtain ⟨hFy, h1, huni⟩ := hS k v n
  have hIL := hFy.1 β hβ
  have hK : ∀ κ ∈ KO v n, ∀ g, Sph v β (g * κ) = Sph v β g :=
    fun κ hκ g => hIL.2 κ (LocalZetaIwahoriEigenvector.mem_congruenceSubgroup_one_of_mem_integralGL (hbas k) (hcmp k n) hκ) g
  obtain ⟨U, hU, hbij⟩ := hcos k v n i ϖ hϖ hi
  let T : GL (Fin n) (v.adicCompletion k) → ℂ := fun g =>
    ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n), Sph v β (g * h.out)
  have hT : IsInducedOfLevel v (List.ofFn β) 1 T := by
    refine ⟨fun y t g hy => ?_, fun κ hκ g => sum_left hK _ g κ hκ.1⟩
    simp only [T]
    rw [sum_cos hK hbij, sum_cos hK hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_assoc (y * dg t)]
    exact hIL.1 y t _ hy
  have hT1 : T 1 = (√(q v) : ℂ) ^ (i * (n - i)) * (Finset.univ.val.map β).esymm i := by
    simp only [T]
    rw [sum_cos hK hbij, Finset.esymm_map_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hc : I.card = i := (Finset.mem_powersetCard.1 hI).2
    have hu : ∀ u ∈ U I, Sph v β (1 * (u * dg fun j => if j ∈ I then ϖ else 1)) =
        ∏ j : Fin n, IwahoriForms.chU v (List.ofFn β) j (if j ∈ I then ϖ else 1) *
          ((‖((if j ∈ I then ϖ else 1 : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) :=
      fun u hu => by
        have := hIL.1 u (fun j => if j ∈ I then ϖ else 1) 1 ((hU I).2 u hu).2
        rw [h1 β hβ, mul_one, mul_one] at this
        rw [one_mul, this]
    rw [Finset.sum_congr rfl hu, Finset.sum_const, nsmul_eq_mul, ← hc, ← wt (hbas k) hϖ β I]
    congr 1
    rw [← Complex.ofReal_pow, ← (hU I).1]
    simp
  have := congrFun (huni β hβ T hT) g
  rw [Pi.smul_apply, smul_eq_mul, hT1] at this
  exact this

end GeneralLinearForms.Proofs₂.UnramifiedHeckeEigenvalues
