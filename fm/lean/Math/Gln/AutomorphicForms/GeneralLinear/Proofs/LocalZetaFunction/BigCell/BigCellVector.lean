import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.CongruenceFactorization

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_iff uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one uni_conj invTranspose_invTranspose₉)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS mem_congruenceSubgroup_iff₂)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem step (g1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {t₁ : v.adicCompletion k} (h1 : ‖t₁‖ < 1)
    {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (hc : IsTrivialOnOneUnits v t₁ χ) {U : Subgroup (GL (Fin n) (v.adicCompletion k))} (hU : IsUnipotentCongruenceSubgroup v t₁ U)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : OpenCellSection v χ U F) {κ g : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t₁)
    (hg : InC v (U : Set (GL (Fin n) (v.adicCompletion k))) g) : F (g * κ) = F g ∧ InC v (U : Set (GL (Fin n) (v.adicCompletion k))) (g * κ) := by
  obtain ⟨y, t, y', hy', hy, rfl⟩ := hg
  obtain ⟨y₂, τ, y₂', hy₂', hy₂, hτ, hτ1, e⟩ := fact g1 Bs C hm h1 hU ((KlS Bs C v t₁).mul_mem (congruenceFactorization_aux Bs h1 hU hy') hκ)
  have e1 : y * dg t * wl n * y' * κ = y * dg t * (y₂ * dg τ * wl n * y₂') := by rw [← e]; group
  refine ⟨?_, ?_⟩
  · rw [e1, hF.ind y t _ hy, cellFunction_apply_bigCell hF τ hy₂ hy₂', cellFunction_apply_bigCell hF t hy hy', torusCharacter_eq_one_of_units (fun i => hc _ _ (hτ i)) hτ1, mul_one]; rfl
  · rw [e1]
    exact inc_left t hy ⟨y₂, τ, y₂', hy₂', hy₂, rfl⟩

theorem main : IwahoriForms.St_g1 → AdelicAnalysis.St_bas → ReductionTheory.St_mat → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → St_e0 := by
  intro g1 bas mat cmp _ _ _ _ _ _ _ _ _ _ _ k _ _ v n χ U hχ hU
  refine ⟨⟨BigCellFunction₂ χ U, fun g hg => by_contra fun h => hg (dif_neg h), Ind_FF hχ hU, fun y hy => ?_⟩, fun F F' h h' => cellFunction_unique h h', ?_⟩
  · have := FF_bigCell_eq_mm χ hU (y := 1) 1 uni_one hy
    rw [diagonal_one_eq_one₃, one_mul, one_mul] at this
    rw [this]
    exact torusCharacter_eq_one_of_units (fun i => chi_one hχ i) fun i => by simp
  · intro t₁ _ h1 hc hN F hF κ hκ g
    show F (g * κ) = F g
    by_cases hg : InC v (U : Set (GL (Fin n) (v.adicCompletion k))) g
    · exact (step g1 (bas k) (cmp k n) (mat _ n) h1 hc hN hF hκ hg).1
    · have h2 : ¬ InC v (U : Set (GL (Fin n) (v.adicCompletion k))) (g * κ) := fun h => hg (by
        have := (step g1 (bas k) (cmp k n) (mat _ n) h1 hc hN hF ((KlS (bas k) (cmp k n) v t₁).inv_mem hκ) h).2
        rwa [mul_inv_cancel_right] at this)
      rw [by_contra fun e => hg (hF.sup g e), by_contra fun e => h2 (hF.sup _ e)]

end GeneralLinearForms.Proofs₂.BigCellVector
