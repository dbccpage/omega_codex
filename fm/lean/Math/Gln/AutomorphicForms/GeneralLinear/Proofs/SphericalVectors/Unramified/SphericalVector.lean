import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Unramified.IwasawaUniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.Conjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedSphericalVector₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.BigCellVector (mm)
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (unramifiedCharacter_eq_getD_zpow)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem lp_mono (l : Fin n → ℤ) (c : Fin n → ℂ) : GammaMultiplicativity.LPf fun β : Fin n → ℂ => ∏ i, β i ^ l i * c i := by
  refine ⟨∏ i, (MvPolynomial.X i ^ (l i + (∑ i, (l i).natAbs : ℕ)).toNat * MvPolynomial.C (c i)), ∑ i, (l i).natAbs, fun β hβ => ?_⟩
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have h1 : (l i).natAbs ≤ ∑ i, (l i).natAbs :=
    Finset.single_le_sum (f := fun i => (l i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnn : 0 ≤ l i + (∑ i, (l i).natAbs : ℕ) := by omega
  have h2 : β i ^ (l i + (∑ i, (l i).natAbs : ℕ)).toNat = β i ^ l i * β i ^ (∑ i, (l i).natAbs) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_add₀ (hβ i), zpow_natCast]
  rw [h2]; ring

theorem iwasawaTorusCharacter_ofFn_eq_prod (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (β : Fin n → ℂ) (g : GL (Fin n) (v.adicCompletion k)) :
    IwasawaTorusCharacter (IwahoriForms.chU v (List.ofFn β)) ϖ g = ∏ i : Fin n, β i ^ lw ϖ g i *
      ((‖(pw ϖ (lw ϖ g) i : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ) := by
  unfold IwasawaTorusCharacter mm
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unramifiedCharacter_eq_getD_zpow _ _ _ _ (norm_uniformizerPow₄ hb hϖ _ i), neg_neg, getD_fin]

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → SphericalVectors.St_S := by
  intro hb _ _ _ _ _ hc _ _ _ _ _ _ _ _ _ _ _ hiwa k _ _ v n
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation.exUnif v
  have H : UniqueIwasawaDecomposition n ϖ := hiwa k v n ϖ hϖ
  have hM : ∀ β ∈ GammaMultiplicativity.Tor n, IsInducedOfLevel v (List.ofFn β) 1 (IwasawaTorusCharacter (n := n) (IwahoriForms.chU v (List.ofFn β)) ϖ) ∧ IwasawaTorusCharacter (n := n) (IwahoriForms.chU v (List.ofFn β)) ϖ 1 = 1 :=
    fun β hβ => ⟨⟨iwasawaTorusCharacter_mem_induced hb hc hϖ H (chM (hb k) hβ) (ch1 _), Lj_one_Md_of_Iw H _⟩, iwasawaTorusCharacter_one H (ch1 _)⟩
  have key : ∀ β ∈ GammaMultiplicativity.Tor n, SphericalVectors.Sph v β = IwasawaTorusCharacter (n := n) (IwahoriForms.chU v (List.ofFn β)) ϖ := fun β hβ => by
    have hs : IsInducedOfLevel v (List.ofFn β) 1 (SphericalVectors.Sph v β) ∧ SphericalVectors.Sph v β 1 = 1 :=
      Classical.epsilon_spec (p := fun F => IsInducedOfLevel v (List.ofFn β) 1 F ∧ F 1 = 1) ⟨_, hM β hβ⟩
    funext g
    rw [uniq hb hc H hs.1.1 hs.1.2 g, hs.2, mul_one]
  refine ⟨⟨fun β hβ => ?_, fun g => ?_⟩, fun β hβ => ?_, fun β hβ F hF => ?_⟩
  · rw [key β hβ]; exact (hM β hβ).1
  · obtain ⟨p, N, hp⟩ := lp_mono (lw ϖ g) fun i => ((‖(pw ϖ (lw ϖ g) i : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)
    refine ⟨p, N, fun β hβ => ?_⟩
    rw [← hp β hβ]
    beta_reduce
    rw [key β hβ, iwasawaTorusCharacter_ofFn_eq_prod hb hϖ]
  · rw [key β hβ]; exact (hM β hβ).2
  · funext g
    rw [key β hβ, Pi.smul_apply, smul_eq_mul, uniq hb hc H hF.1 hF.2 g, mul_comm]

end GeneralLinearForms.Proofs₂.UnramifiedSphericalVector₂
