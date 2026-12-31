import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

theorem Abel.thom_proof [UptoEnergy] : WeakLaws → ThomStep → Thom := by
  intro hlaw hstep S P Q I hj
  induction hj with
  | step hψ hz hw => exact hstep S _ _ _ hψ _ hz _ hw
  | @trans P Q R I J _ _ ih₁ ih₂ =>
    obtain ⟨f, β, hf, hfI⟩ := ih₁
    obtain ⟨f', β', hf', hfJ⟩ := ih₂
    obtain ⟨hint, -, -, hmul⟩ := (hlaw S).1 _ f β hf
    obtain ⟨hint', -, -, -⟩ := (hlaw S).1 _ f' β' hf'
    obtain ⟨h, hh, he⟩ := hmul _ f' β' hf'
    rw [sub_add_sub_cancel'] at hh
    refine ⟨h, β + β', hh, fun a b hab => ?_⟩
    have hβa : ∀ γ : S.C → ℂ, S.IsSmoothEverywhere 0 1 γ → S.AreaIntegrable fun R => γ R * a R := fun γ hγ =>
      Surf.areaIntegrable_of_surfaceContDiffAt fun R => by
        simpa using ((hγ R).surfaceContDiffAt_of_smoothAt 0).mul ((hab.1 R).surfaceContDiffAt_of_smoothAt 0)
    have e₁ : (S.int fun R => (β + β') R * a R) =
        (S.int fun R => β R * a R) + S.int fun R => β' R * a R := by
      rw [← Surf.int_add (hβa β hf.1) (hβa β' hf'.1)]
      simp only [Pi.add_apply, add_mul]
    have e₂ : (S.int fun R => S.del 0 h R / h R * b R) =
        (S.int fun R => S.del 0 f R / f R * b R) + S.int fun R => S.del 0 f' R / f' R * b R := by
      rw [← Surf.int_add (hint b hab.2.1) (hint' b hab.2.1)]
      apply Surf.int_congr
      filter_upwards [he] with R hR
      simp only [Pi.div_apply, Pi.add_apply] at hR
      rw [hR, add_mul]
    rw [e₁, e₂, Pi.add_apply, Pi.add_apply]
    linear_combination hfI a b hab + hfJ a b hab

end AbcNumberFields.Torelli
