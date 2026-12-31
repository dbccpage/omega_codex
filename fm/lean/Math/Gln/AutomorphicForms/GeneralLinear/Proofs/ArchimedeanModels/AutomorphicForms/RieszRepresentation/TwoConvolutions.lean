import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SymmetricBumpOperator

open Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology

namespace GeneralLinearForms.Proofs₂.RieszRepresentationBumps
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : RieszRepresentationWithSmoothing → GeneralLinearForms.ConverseTheoremPreliminaries.SliceMeasureIntegration → BumpProductSymmetricOperator → GodementBoundForBumps → BumpProductRieszRepresentation := by
  intro rzP slz cjT god2 k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hU β hβ 𝒴 hle hcl hst Λ ⟨C', hC'⟩
  haveI : IsFiniteMeasure (mu0 k f.n) := (slz k f.n f.pos).1
  obtain ⟨C, hC⟩ := god2 k 𝕜 μ ι A f M 𝒰 hμ hU β hβ
  obtain ⟨T, hT, hsym⟩ := cjT k 𝕜 μ ι A f M 𝒰 hμ hU β hβ
  have hmem : ∀ b : 𝒴, (T ⟨b.1, hle b.2⟩).1 ∈ 𝒴 := by
    intro b
    obtain ⟨b', hb', he⟩ := hst b.1 b.2
    have : (T ⟨b.1, hle b.2⟩).1 = b' := by apply DFunLike.coe_injective; rw [hT, he]
    rw [this]; exact hb'
  let TT : 𝒴 →ₗ[ℂ] 𝒴 :=
    { toFun := fun b => ⟨(T ⟨b.1, hle b.2⟩).1, hmem b⟩
      map_add' := fun a b => by
        apply Subtype.ext
        have h := congrArg (fun z : 𝒰 => z.1) (map_add T ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩)
        exact h
      map_smul' := fun c b => by
        apply Subtype.ext
        have h := congrArg (fun z : 𝒰 => z.1) (map_smul T c ⟨b.1, hle b.2⟩)
        exact h }
  let LL : 𝒴 →ₗ[ℂ] ℂ :=
    { toFun := fun b => Λ (b.1 : G k f.n → ℂ)
      map_add' := fun a b => by
        show Λ ((a.1 + b.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = _
        rw [BoundedContinuousFunction.coe_add, map_add]
      map_smul' := fun c b => by
        show Λ ((c • b.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = _
        have : ((c • b.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = c • (b.1 : G k f.n → ℂ) := rfl
        rw [this, map_smul]; rfl }
  obtain ⟨p, hp, hpe, _⟩ := rzP (G k f.n) (mu0 k f.n) 𝒴 𝒴 TT TT LL (max C 0) (max C' 0) hcl le_rfl (le_max_right _ _)
    (fun b => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => ?_
      show ‖((T ⟨b.1, hle b.2⟩).1 : G k f.n → ℂ) g‖ ≤ _
      rw [hT]
      refine (hC b.1 (hle b.2) g).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun g => norm_nonneg _))
    (fun a b => hsym ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩)
    (le_max_right _ _)
    (fun b => by
      refine (hC' b.1 b.2).trans ?_
      unfold n2
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun g => by positivity))
  refine ⟨p, hp, fun b hb => ?_⟩
  have h1 := hpe ⟨b, hb⟩
  have h2 : LL (TT ⟨b, hb⟩) = Λ (archKernelOperatorProd μ A β b) := by
    show Λ ((T ⟨b, hle hb⟩).1 : G k f.n → ℂ) = _
    rw [hT]
  rw [← h2]; exact h1

end GeneralLinearForms.Proofs₂.RieszRepresentationBumps
