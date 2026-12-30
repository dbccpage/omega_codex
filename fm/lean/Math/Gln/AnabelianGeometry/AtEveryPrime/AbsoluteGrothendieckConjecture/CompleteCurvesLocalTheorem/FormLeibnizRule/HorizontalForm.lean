import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FormLeibnizRule.HorizontalForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FormLeibnizRule.KoszulDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.FormLeibnizRule₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Du AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv hasCyclotomicDeriv_congr hasCyclotomicDeriv_smul hasCyclotomicDeriv_cyclotomic_zpow hasCyclotomicDeriv_pi sc_S sc_diff_atEveryPrime sc_iota)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem EA_eq_of_action_derivative_atEveryPrime (hL : OpenSubgroupModule.IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) {f g : padicComplexPowerSeries p h} (hd : hasCyclotomicDeriv (fun σ => powerSeriesActionRingHom act σ f) f g) :
    LogarithmicVectorField p N f = g := by
  have h1 := congrFun (sc_diff_atEveryPrime (OpenSubgroupModule.SenAtEveryPrime.sen_trivial_module hL) (v := fun _ => f) (w := fun _ => g)
    (hasCyclotomicDeriv_pi fun i => hasCyclotomicDeriv_congr (K := ⊤) isOpen_univ (fun σ _ => by
      simp only [semilinearVectorAction₂, cocycleOverPadicComplex]
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, action_eq_powerSeriesActionRingHom]) hd)) 0
  simpa [OpenSubgroupModule.SenOperatorOnVectors] using h1

theorem koszulVector_mem_S_atEveryPrime (hS : OpenSubgroupModule.SenAtEveryPrime p act N U T) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {φ : Fin R → padicComplexPowerSeries p h}
    (hφ : ∀ σ ∈ H, φ ᵥ* (U σ).map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) = powerSeriesActionRingHom act σ ∘ φ)
    {a b : Fin R → padicComplexPowerSeries p h} (ha : a ∈ sc_S act N U T) (hb : b ∈ sc_S act N U T) :
    koszulVector₂ φ a b ∈ sc_S act N U T := by
  obtain ⟨t, ht⟩ := exists_PD_koszulVector φ ha hb
  have h1 : hasCyclotomicDeriv (fun σ => semilinearVectorAction₂ p act U σ (koszulVector₂ φ a b)) (koszulVector₂ φ a b) t :=
    hasCyclotomicDeriv_congr hH (fun σ hσ => by
      rw [actV_eq_map_mulVec act U σ (koszulVector₂ φ a b), koszulVector_equivariant _ _ _ (hφ σ hσ), ← actV_eq_map_mulVec, ← actV_eq_map_mulVec]) ht
  rw [← sc_diff_atEveryPrime hS h1] at h1
  exact h1

theorem form_pairing_leibniz_ThA_atEveryPrime (hS : OpenSubgroupModule.SenAtEveryPrime p act N U T) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) {W W' : Fin R → padicComplexPowerSeries p h} (hW : W ∈ sc_S act N U T)
    (hW' : W' ∈ sc_S act N U T)
    (hE : ∀ σ ∈ H, (inversionRingHom ∘ semilinearVectorAction₂ p act U σ W') ⬝ᵥ (B *ᵥ semilinearVectorAction₂ p act U σ W) =
        C (chi p (σ : padicAbsGaloisGroup p)) * powerSeriesActionRingHom act σ ((inversionRingHom ∘ W') ⬝ᵥ (B *ᵥ W))) :
    LogarithmicVectorField p N ((inversionRingHom ∘ W') ⬝ᵥ (B *ᵥ W)) + (inversionRingHom ∘ W') ⬝ᵥ (B *ᵥ W) - (inversionRingHom ∘ W') ⬝ᵥ (B *ᵥ OpenSubgroupModule.SenOperatorOnVectors p N T W) -
      (inversionRingHom ∘ OpenSubgroupModule.SenOperatorOnVectors p N T W') ⬝ᵥ (B *ᵥ W) = 0 := by
  have h1 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_cyclotomic_zpow (p := p) (-1)) (PD_form_leibniz B hW hW')
  rw [one_smul, one_smul] at h1
  rw [EA_eq_of_action_derivative_atEveryPrime hS.1 (hasCyclotomicDeriv_congr hH (fun σ hσ => by
    have e : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) = chi p (σ : padicAbsGaloisGroup p) := by rw [sc_iota]; rfl
    beta_reduce
    rw [hE σ hσ, e, ← smul_eq_C_mul, smul_smul, _root_.zpow_neg_one, inv_mul_cancel₀ (chi_inertia_ne_zero σ), one_smul]) h1)]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]
  ring

end

theorem form_leibniz_on_koszul_jets_atEveryPrime (hS0 : ClosedSurfaceClasses.UnconditionalSenOperator.SenMatrixOnSmallerGroupAtEveryPrime p) (hp : 2 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (φ : Fin R → padicComplexPowerSeries p (d + 1 + e)) (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hφ : ∀ σ ∈ H, φ ᵥ* (U σ).map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) = powerSeriesActionRingHom act σ ∘ φ)
    (hE : ∀ σ ∈ H, ∀ a b a' b' : Fin R → padicComplexPowerSeries p (d + 1 + e),
      (inversionRingHom ∘ semilinearVectorAction₂ p act U σ (koszulVector₂ φ a' b')) ⬝ᵥ (B *ᵥ semilinearVectorAction₂ p act U σ (koszulVector₂ φ a b)) =
        C (chi p (σ : padicAbsGaloisGroup p)) * powerSeriesActionRingHom act σ ((inversionRingHom ∘ koszulVector₂ φ a' b') ⬝ᵥ (B *ᵥ koszulVector₂ φ a b)))
    (r0 : Fin R) (hr0 : φ r0 ≠ 0) (v v' : Fin R → padicComplexPowerSeries p (d + 1 + e)) (hv : φ ⬝ᵥ v = 0) (hv' : φ ⬝ᵥ v' = 0) :
    (inversionRingHom ∘ v') ⬝ᵥ ((B.map (senDerivation₂ p d e c t) + B - B * T - (T.map inversionRingHom)ᵀ * B) *ᵥ v) = 0 := by
  classical
  have hιE : ∀ a, senDerivation₂ p d e c t (inversionRingHom a) = inversionRingHom (senDerivation₂ p d e c t a) := fun a => by
    rw [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, eulerOperator_comm_invA hB.1 hL]
  obtain ⟨act', N, -, hGH, hact, hEA, -, hS, -⟩ := hS0 hp d e R act c up U T hB H hH
  have hA : ∀ σ ∈ act'.G, powerSeriesActionRingHom act' σ = powerSeriesActionRingHom act σ := fun σ hσ => RingHom.ext fun f => by
    rw [← action_eq_powerSeriesActionRingHom, ← action_eq_powerSeriesActionRingHom]
    unfold semilinearSeriesAction₂ openActionMatrixEntry
    rw [hact σ hσ]
  have hV : ∀ σ ∈ act'.G, ∀ x, semilinearVectorAction₂ p act' U σ x = semilinearVectorAction₂ p act U σ x := fun σ hσ x => by
    rw [actV_eq_map_mulVec, actV_eq_map_mulVec, hA σ hσ]
  have hT : ∀ x, OpenSubgroupModule.SenOperatorOnVectors p N T x = senDerivation₂ p d e c t ∘ x + T *ᵥ x := fun x => funext fun r => by
    rw [OpenSubgroupModule.SenOperatorOnVectors, hEA t u hL]; rfl
  have hK := fun a b => koszulVector_mem_S_atEveryPrime hS act'.G_open (φ := φ) (fun σ hσ => by rw [hA σ hσ, hφ σ (hGH hσ)]) (a := a) (b := b)
  refine bilinear_cycles_eq_zero_of_koszulVector _ φ (inversionRingHom ∘ φ) r0 hr0 (fun h0 => hr0 (inversionHom_injective (h0.trans (map_zero _).symm)))
    (fun a b a' b' => ?_) v (inversionRingHom ∘ v') hv (by rw [← ringHom_map_dotProduct_comp, hv', map_zero])
  ext1 I
  set k := multiIndexTotalDegree I
  suffices hmem : koszulVector₂ (inversionRingHom ∘ φ) a' b' ⬝ᵥ ((B.map (senDerivation₂ p d e c t) + B - B * T - (T.map inversionRingHom)ᵀ * B) *ᵥ
      koszulVector₂ φ a b) ∈ higherOrderIdeal (d + 1 + e) k from (hmem I le_rfl).trans (map_zero _).symm
  obtain ⟨n, M, hM, hSp⟩ := exists_differentiable_vectors_span_jets_atEveryPrime hS k
  refine bilinear_koszulVector_mem_of_span hSp (spansModIdeal_involution hSp inversionRingHom (fun x => by rw [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, invA_invA]) inversion_mem_higherOrderIdeal)
    _ _ _ (fun l1 l2 l3 l4 => ?_) a b a' b'
  have h1 := form_pairing_leibniz_ThA_atEveryPrime hS act'.G_open B (hK _ _ (hM l1) (hM l2)) (hK _ _ (hM l3) (hM l4))
    fun σ hσ => by rw [hV σ hσ, hV σ hσ, hA σ hσ, hE σ (hGH hσ)]
  rw [hT, hT, hEA t u hL] at h1
  rw [← map_koszulVector, ← derivation_defect_eq_dotProduct_mulVec _ (eulerOperator_add₃ c t) (eulerOperator_mul₃ c t) inversionRingHom hιE, h1]
  exact Ideal.zero_mem _

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.FormLeibnizRule₂
