import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.PadicLimit
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isHomModPrimePow_toZModPow (m : ℕ) {F : Type} [Group F] [TopologicalSpace F] (G : Subgroup F)
    (l : F → ℤ_[p]) (hl : IsHom p G l) : IsHomModPrimePow p m G (fun x => PadicInt.toZModPow m (l x)) := by
  refine ⟨?_, fun x hx y hy => by
    show PadicInt.toZModPow m (l (x * y)) = _
    rw [hl.2 x hx y hy, map_add]⟩
  have lc : Continuous (fun x : G => l x) := continuousOn_iff_continuous_restrict.1 hl.1
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  refine ⟨(fun y : G => l y) ⁻¹' Metric.ball (l x) ((p : ℝ) ^ (-(m : ℤ))),
    Metric.isOpen_ball.preimage lc, Metric.mem_ball_self hpos, fun y hy => ?_⟩
  have h1 : ‖l y - l x‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    have h2 : dist (l y) (l x) < (p : ℝ) ^ (-(m : ℤ)) := hy
    rw [dist_eq_norm] at h2
    exact h2.le
  have h3 := toZModPow_eq_zero_of_norm_le₂ p m _ h1
  rw [map_sub] at h3
  exact sub_eq_zero.1 h3

theorem isHomModPrimePow_zero (m : ℕ) {F : Type} [Group F] [TopologicalSpace F] (G : Subgroup F) :
    IsHomModPrimePow p m G (fun _ => 0) :=
  ⟨IsLocallyConstant.const 0, fun _ _ _ _ => (add_zero 0).symm⟩

theorem sum_flags {A : Type} [AddCommMonoid A] {k R : ℕ} (ωs : Fin k × Bool → Fin R) (ω : Fin R)
    (T : Fin k × Bool → A) :
    ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), T f =
      ∑ s, ((if ωs (s, true) = ω then T (s, true) else 0) +
        (if ωs (s, false) = ω then T (s, false) else 0)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => Fintype.sum_bool _
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
