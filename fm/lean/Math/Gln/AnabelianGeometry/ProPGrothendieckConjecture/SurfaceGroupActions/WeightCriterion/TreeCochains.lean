import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CoboundarySurjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FlagInvariance

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
theorem boundedCochainGluing_holds : BoundedCochainGluing := by
  intro p _ Q _ _ _ _ _ g S A _ _ _ M _ _ hp hM σ h0 R hR
  have i {B : Type} (φ : Fin (S.r + 1) → Q → B) : (∀ v f f', (∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), f' = f * S.π v s) → φ v f' = φ v f) ↔ ∀ v f, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), φ v (f * S.π v s) = φ v f :=
    ⟨fun h v f s m => h v f _ ⟨s, m, rfl⟩, by rintro h v f _ ⟨s, m, rfl⟩; exact h v f s m⟩
  refine ⟨fun φ h => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨a, b, c⟩ := (hR φ).1 h
    exact norm_sub_le_of_edge_norm_le (p := p) (fun v f f' => ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), f' = f * S.π v s) (fun i => S.vx (i, false)) (fun i => S.vx (i, true)) (fun i f => f * S.τ i)
      (fun ψ u w => S.conn ψ u ((i ψ).1 w)) hM φ a ((i φ).2 b) fun j f => (c j f).symm ▸ h0 j f
  · obtain ⟨φ, a, b, c⟩ := exists_continuous_coboundary_eq (p := p) (fun v f f' => ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), f' = f * S.π v s) (fun j f f' => ∃ a, f' = f * S.y (j, true) a)
      (fun i => S.vx (i, false)) (fun i => S.vx (i, true)) (fun i f => f * S.τ i) hp
      (fun ρ u w => by
        obtain ⟨ψ, a, b, c⟩ := S.sur ρ u fun j f a => w j f _ ⟨a, rfl⟩
        exact ⟨ψ, a, (i ψ).2 b, c⟩) (fun j => continuous_mul_const _)
      (by
        rintro ψ u w j f _ ⟨a, rfl⟩
        refine ⟨?_, apply_mul_flag_eq_of_vertex_invariant S (j, true) (u _) ((i ψ).1 w _) f a⟩
        have e : f * S.y (j, true) a * S.τ j = f * S.τ j * S.y (j, false) a⁻¹ := by
          rw [map_inv, eq_inv_of_mul_eq_one_right (S.edge j a)]; group
        exact e ▸ apply_mul_flag_eq_of_vertex_invariant S (j, false) (u _) ((i ψ).1 w _) _ _)
      (M := M + 1) (by linarith) σ (fun j f => by linarith [h0 j f]) h1 (by rintro j f _ ⟨a, rfl⟩; exact h2 j f a)
    exact ⟨φ, (hR φ).2 ⟨a, (i φ).1 b, c⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
