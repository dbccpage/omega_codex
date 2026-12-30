import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.CompactIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem inNr {v : Pl k} (hq : 1 < q v) (y : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : ∃ r₁ : ℤ, ∀ r ≥ r₁, ∀ J : Subgroup (GL (Fin n) (v.adicCompletion k)), IsNr v r J → y ∈ J := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ a : Fin n, ∑ b : Fin n, ‖y.val a b‖) hq
  refine ⟨N, fun r hr J hJ => (hJ y).2 ⟨hy, fun a b hab => ?_⟩⟩
  have h1 : ‖y.val a b‖ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖y.val a b‖ :=
    (Finset.single_le_sum (f := fun b => ‖y.val a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b : Fin n, ‖y.val a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  have hab' : (1 : ℤ) ≤ (b.val : ℤ) - a.val := by have : a.val < b.val := hab; omega
  have hr0 : (0 : ℤ) ≤ r := le_trans (Int.natCast_nonneg N) hr
  have h2 : (N : ℤ) ≤ r * ((b.val : ℤ) - a.val) := by nlinarith
  calc ‖y.val a b‖ ≤ q v ^ N := h1.trans hN.le
    _ = q v ^ (N : ℤ) := (zpow_natCast _ _).symm
    _ ≤ q v ^ (r * ((b.val : ℤ) - a.val)) := zpow_le_zpow_right₀ hq.le h2

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → ReductionTheory.St_mat → GodementJacquet.St_nu → UnipotentSubgroupsCompact → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → WhittakerFunctionalUniqueLinear := by
  intro hbas hpsi hmat hnu hnrE _ hq1 hlcF _ _ _ _ _ _ _ _ _ k _ _ v n c F F' ℓ ℓ' a hF hF' ⟨r₀, h₀⟩
  haveI : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  have hcpt : ∀ (r : ℤ) (J : Subgroup (GL (Fin n) (v.adicCompletion k))), IsNr v r J → IsCompact (J : Set (GL (Fin n) (v.adicCompletion k))) := by
    intro r J hJ
    obtain ⟨J', hJ', hc⟩ := (hnrE k v n).1 r
    have : (J : Set (GL (Fin n) (v.adicCompletion k))) = J' := by
      ext y; exact ((hJ y).trans (hJ' y).symm)
    rw [this]; exact hc
  have hpc := continuous_unipotentChar (n := n) hbas hpsi v c
  have hint : ∀ (f : GL (Fin n) (v.adicCompletion k) → ℂ), Continuous f → ∀ (r : ℤ) (J : Subgroup (GL (Fin n) (v.adicCompletion k))) ν, IsNr v r J → IsHaarProbabilityOn J ν → Integrable (fun y => f (wl n * y) * conj (psN v c y)) ν := fun f hf r J ν hJ hν =>
    intN J ν (hcpt r J hJ) hν _ ((hf.comp (continuous_const_mul _)).mul (Complex.continuous_conj.comp hpc))
  refine ⟨fun ⟨r₁, h₁⟩ => ?_, fun ⟨r₁, h₁⟩ => ⟨max r₀ r₁, fun r hr J ν hJ hν => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨J, hJ, hc⟩ := (hnrE k v n).1 (max r₀ r₁)
    obtain ⟨ν, hν⟩ := hnu (v.adicCompletion k) n J hc
    rw [← h₀ _ (le_max_left _ _) J ν hJ hν, ← h₁ _ (le_max_right _ _) J ν hJ hν]
  · rw [← h₀ r ((le_max_left _ _).trans hr) J ν hJ hν, ← h₁ r ((le_max_right _ _).trans hr) J ν hJ hν]
    unfold eN
    have e1 : (fun y => (a • F + F') (wl n * y) * conj (psN v c y)) = fun y => a * (F (wl n * y) * conj (psN v c y)) + F' (wl n * y) * conj (psN v c y) := by
      funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, integral_add ((hint F hF r J ν hJ hν).const_mul a) (hint F' hF' r J ν hJ hν), integral_const_mul]
    ring
  · obtain ⟨r₁, hr₁⟩ := inNr hq y hy
    refine ⟨max r₀ r₁, fun r hr J ν hJ hν => ?_⟩
    rw [← h₀ r ((le_max_left _ _).trans hr) J ν hJ hν]
    have hyJ : y ∈ J := hr₁ r ((le_max_right _ _).trans hr) J hJ
    unfold eN
    have hmap := (hν.inv y hyJ).2
    set gg : GL (Fin n) (v.adicCompletion k) → ℂ := fun y'' => F (wl n * y'') * conj (psN v c (y'' * y⁻¹)) with hgg
    have hggc : Continuous gg := (hF.comp (continuous_const_mul _)).mul (Complex.continuous_conj.comp (hpc.comp (continuous_mul_const _)))
    have e1 : ∫ y', F (wl n * y' * y) * conj (psN v c y') ∂ν = ∫ y'', gg y'' ∂ν := by
      conv_rhs => rw [← hmap]
      rw [integral_map (continuous_mul_const y).aemeasurable hggc.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
      simp only [hgg, mul_assoc, mul_inv_cancel, mul_one]
    have e2 : ∫ y'', gg y'' ∂ν = ∫ y'', psN v c y * (F (wl n * y'') * conj (psN v c y'')) ∂ν := by
      refine integral_congr_ae (hν.ae.mono fun y'' hy'' => ?_)
      simp only [hgg]
      rw [psNmul hbas hpsi hmat v c y'' y⁻¹ ((hJ y'').1 hy'').1 (uniInv hmat y hy), map_mul, conj_unipotentChar_inv hbas hpsi hmat v c y hy]; ring
    rw [e1, e2, integral_const_mul]; ring

end GeneralLinearForms.Proofs₂.WhittakerFunctionalEquivariance
