import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology

section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)

structure isBasePointDataAtEveryPrime : Prop where
  cr : Continuous r
  cl : IsClosed (B : Set Γ)
  bi : ∀ s ∈ B, r s = 1 → In s
  nb : ∀ U ∈ nhds (1 : Γ), ∀ᶠ t in nhds 1, ∃ s ∈ U, s ∈ B ∧ r s = t
  fp : ∀ (E n : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype n] [DecidableEq n] (π : E →* Γ) (ρ : E →* Matrix n n ℚ_[p]),
      Continuous π → IsOpen (π.range : Set Γ) → Continuous ρ → (∀ e i j, ‖ρ e i j‖ ≤ 1) → (∀ e, In (π e) → ρ e = 1) →
      ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelationAtEveryPrime Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
        EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) ρ (SenExponentialRelationAtEveryPrime Ξ) →
        ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
variable {X : FrAtEveryPrime p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
variable {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : X.E →* Matrix n n ℚ_[p]}

theorem exists_openNormal_integral_commuting_atEveryPrime (h : IsOuterRepresentationAtEveryPrime ρ) : ∃ U : OpenNormalSubgroup X.E, ∀ x ∈ U, (∀ i j, ‖ρ x i j‖ ≤ 1) ∧ (∀ q, X.κ x = X.κ (X.j q) → ρ x = 1) ∧ ∀ q, Commute (ρ (X.j q)) (ρ x) := by
  have f : (Set.range (ρ ∘ X.j)).Finite := IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun q => by
    have : Tendsto (q⁻¹ * ·) (nhds q) (nhds 1) := (continuous_const_mul q⁻¹).tendsto' _ _ (by simp)
    filter_upwards [this h.2.2] with y m
    have m : ρ (X.j (q⁻¹ * y)) = 1 := m
    simpa [← map_mul] using congrArg (ρ (X.j q) * ·) m)
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ρ ⁻¹' ((Set.range (ρ ∘ X.j) \ {1})ᶜ ∩ ⋂ i, ⋂ j, {A | A i j ∈ Metric.closedBall 0 1}))
    ((((f.subset Set.sdiff_subset).isClosed.isOpen_compl).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j))).preimage h.1) (by
      simp only [Set.mem_preimage, map_one, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨by simp, fun i j => by by_cases e : i = j <;> simp [one_apply, e]⟩)
  have a : ∀ x ∈ U, ∀ q, X.κ x = X.κ (X.j q) → ρ x = 1 := fun x m q e => by
    have : ρ ((X.j q)⁻¹ * x) = 1 := h.2.1 (show X.κ _ = 1 by simp [e])
    by_contra o
    exact (k m).1 ⟨⟨q, by simpa [← map_mul] using (congrArg (ρ (X.j q) * ·) this).symm⟩, o⟩
  refine ⟨U, fun x m => ⟨fun i j => by simpa using Set.mem_iInter₂.1 (k m).2 i j, a x m, fun q => ?_⟩⟩
  have := a (x * (X.j q * x⁻¹ * (X.j q)⁻¹)) (mul_mem m (U.isNormal'.conj_mem _ (inv_mem m) _)) (X.κ x q * q⁻¹) (by rw [map_mul X.j, (X.inn x q).1, map_inv]; simp [mul_assoc])
  simpa [← map_mul, mul_assoc, Commute, SemiconjBy] using (congrArg (· * ρ (X.j q * x)) this).symm

end

end ProPGrothendieck.SurfaceGroupOuterActions.C
