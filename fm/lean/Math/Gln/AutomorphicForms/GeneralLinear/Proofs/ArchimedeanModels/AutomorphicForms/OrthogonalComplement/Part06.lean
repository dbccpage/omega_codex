import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RieszSmoothing

open Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology

namespace GeneralLinearForms.Proofs₂.OrthogonalComplementPartSix
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : RieszRepresentationWithSmoothing → GeneralLinearForms.ConverseTheoremPreliminaries.SliceMeasureIntegration → LevelConvolutionPreservesSpace → LevelConvolutionSymmetric → GodementBoundForLevelKernels → LevelConvolutionRieszRepresentation := by
  intro rzP slz oM oS oG k _ _ _ f M 𝒰 α hU hα Λ ⟨C', hC'⟩
  haveI : IsFiniteMeasure (mu0 k f.n) := (slz k f.n f.pos).1
  obtain ⟨C, hC⟩ := oG k f M 𝒰 α hU hα
  choose T hT1 hT2 using oM k f M 𝒰 α hU hα
  have hint : ∀ (b : AdelicBoundedContinuous k f.n) (g : G k f.n), Integrable (fun y => (α y : ℂ) * b (g * y)) (Measure.haar : Measure (G k f.n)) := by
    intro b g
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hα.cont).mul (b.continuous.comp (continuous_const.mul continuous_id))
    · exact (hα.cpt.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
  have hadd : ∀ a b : AdelicBoundedContinuous k f.n, cv α ((a + b : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = cv α a + cv α b := by
    intro a b; funext g
    simp only [cv, Pi.add_apply, BoundedContinuousFunction.coe_add, mul_add]
    exact integral_add (hint a g) (hint b g)
  have hsm : ∀ (c : ℂ) (b : AdelicBoundedContinuous k f.n), cv α ((c • b : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = c • cv α b := by
    intro c b; funext g
    simp only [cv, Pi.smul_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; funext y; ring
  let TT : 𝒰 →ₗ[ℂ] 𝒰 :=
    { toFun := fun b => ⟨T b.1 b.2, hT1 b.1 b.2⟩
      map_add' := fun a b => by
        apply Subtype.ext; apply DFunLike.coe_injective
        show (T (a.1 + b.1) _ : G k f.n → ℂ) = ((T a.1 a.2 + T b.1 b.2 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ)
        rw [hT2, hadd, BoundedContinuousFunction.coe_add, hT2, hT2]
      map_smul' := fun c b => by
        apply Subtype.ext; apply DFunLike.coe_injective
        show (T (c • b.1) _ : G k f.n → ℂ) = ((c • T b.1 b.2 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ)
        rw [hT2, hsm]; funext x
        show c • cv α b.1 x = c • (T b.1 b.2) x
        rw [← hT2 b.1 b.2] }
  obtain ⟨p, hp, hpe, _⟩ := rzP (G k f.n) (mu0 k f.n) 𝒰 𝒰 TT TT (Λ.comp 𝒰.subtype) (max C 0) (max C' 0) hU.1 le_rfl (le_max_right _ _)
    (fun b => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => ?_
      show ‖(T b.1 b.2 : G k f.n → ℂ) g‖ ≤ _
      rw [hT2]
      refine (hC b.1 b.2 g).trans ?_
      gcongr
      exact le_max_left _ _)
    (fun a b => by
      have := oS k f M 𝒰 α hU hα a.1 a.2 b.1 b.2
      unfold ip at this
      show ∫ x, (T a.1 a.2 : G k f.n → ℂ) x * conj (b.1 x) ∂mu0 k f.n = ∫ x, a.1 x * conj ((T b.1 b.2 : G k f.n → ℂ) x) ∂mu0 k f.n
      rw [hT2, hT2]; exact this)
    (le_max_right _ _)
    (fun b => by
      refine (hC' b.1 b.2).trans ?_
      unfold n2
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun g => by positivity))
  refine ⟨p, hp, fun b hb b' hb' => ?_⟩
  have h1 := hpe ⟨b, hb⟩
  have h2 : b' = T b hb := by apply DFunLike.coe_injective; rw [hb', hT2]
  rw [h2]
  exact h1

end GeneralLinearForms.Proofs₂.OrthogonalComplementPartSix
