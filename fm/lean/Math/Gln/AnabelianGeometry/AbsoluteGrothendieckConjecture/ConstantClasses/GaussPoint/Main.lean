import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.TatePolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Completion

namespace AbsoluteGrothendieck.ConstantClassPlane.GaussPointExistence₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion
noncomputable section

theorem exists_complete_field_isometric_embedding {L : Type} [Field L] (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean (v : L → ℝ))
    (hnt : ∃ x, 1 < v x) :
    ∃ (K1 : Type) (_ : NontriviallyNormedField K1) (_ : IsUltrametricDist K1) (_ : CompleteSpace K1)
      (ψ : L →+* K1), ∀ x, ‖ψ x‖ = v x := by
  letI iN : NontriviallyNormedField (WithAbs v) :=
    { (inferInstance : NormedField (WithAbs v)) with
      non_trivial := by
        obtain ⟨x, hx⟩ := hnt
        exact ⟨WithAbs.toAbs v x, hx⟩ }
  haveI iU : IsUltrametricDist (WithAbs v) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => hv x.ofAbs y.ofAbs
  refine ⟨UniformSpace.Completion (WithAbs v), completionNontriviallyNormedField (WithAbs v), compl_ultra (WithAbs v),
    inferInstance, (valuedFieldCompletionHom (WithAbs v)).comp (WithAbs.equiv v).symm.toRingHom, fun x => ?_⟩
  exact valuedFieldCompletionHom_norm (WithAbs v) _

theorem gaussPoint_exists : Gfx_Cut := by
  intro F _ _ τ hτ
  have hrh : ∀ i, 0 < (fun _ : Fin 1 => τ) i := fun _ => hτ
  obtain ⟨hdom, v, hv, hva⟩ := tateGaussAbsoluteValue_thm (C' := F) (g := 1) (fun _ => τ) hrh
  let cA : F →+* polyradiusTateAlgebra F 1 (fun _ => τ) :=
    (MvPowerSeries.C : F →+* MvPowerSeries (Fin 1) F).codRestrict _ fun a => MvPowerSeries.isRestricted_C _ a
  let xA : polyradiusTateAlgebra F 1 (fun _ => τ) := ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_monomial _ _ 1⟩
  have hc : ∀ a, v (algebraMap _ (FractionRing (polyradiusTateAlgebra F 1 (fun _ => τ))) (cA a)) = ‖a‖ := fun a => by
    rw [hva]; exact polyradiusGaussNorm_C _ a
  obtain ⟨K1, i1, i2, i3, ψ, hψ⟩ := exists_complete_field_isometric_embedding v hv (by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
    exact ⟨_, by rw [hc a]; exact ha⟩)
  let θ : polyradiusTateAlgebra F 1 (fun _ => τ) →+* K1 := ψ.comp (algebraMap _ (FractionRing (polyradiusTateAlgebra F 1 (fun _ => τ))))
  have hθ : ∀ a, ‖θ a‖ = polyradiusGaussNorm (fun _ => τ) (a : MvPowerSeries (Fin 1) F) := fun a => by
    rw [← hva]; exact hψ _
  refine ⟨K1, i1, i2, i3, θ.comp cA, θ xA, fun a => ?_, ?_, fun P i => ?_⟩
  · rw [RingHom.comp_apply, hθ]; exact polyradiusGaussNorm_C _ a
  · rw [hθ]; exact polyradiusGaussNorm_X hrh 0
  · rw [← Polynomial.hom_eval₂, hθ]
    have he : ((Polynomial.eval₂ cA xA P : polyradiusTateAlgebra F 1 (fun _ => τ)) : MvPowerSeries (Fin 1) F) =
        AbsoluteGrothendieck.PadicPeriodAnalysis.Lat.polyToOneVarSeries P :=
      Polynomial.hom_eval₂ P cA (polyradiusTateAlgebra F 1 (fun _ => τ)).subtype xA
    have hle := norm_coeff_mul_le_polyradiusGaussNorm (Polynomial.eval₂ cA xA P).2 (Finsupp.single 0 i)
    rw [he, AbsoluteGrothendieck.PadicPeriodAnalysis.Lat.coeff_ps, Finsupp.prod_single_index (by simp)] at hle
    rw [he]
    simpa using hle

end
end AbsoluteGrothendieck.ConstantClassPlane.GaussPointExistence₂
