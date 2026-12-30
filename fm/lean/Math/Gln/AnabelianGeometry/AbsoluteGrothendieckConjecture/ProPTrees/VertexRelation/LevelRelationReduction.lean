import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.RelationModP
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem jumpRelationUnitCoeffsUnique_of_connectingMapJumps (hD : ConnectingMapJumps p) (hU : CrossingHomNeZero p) (hL : ModPHomLiftsToPadicInt p) : JumpRelationUnitCoeffsUnique p := by
  classical
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hN hprim R r ωs xs hR
  have hc : ∀ s, c s ≠ 1 := fun s => (hM s).1
  have hNJ := noUnitVectorIsJump_of_noPartIsCoboundary p hU hP hS hT hM hN hprim hR
  obtain ⟨ε, hε⟩ := level_fam p hD hP hS hT hR hc hNJ
  obtain ⟨ub, hub, hmod⟩ := toZMod_relation_proportional p hD hL hP hS hT hR hc hNJ
  refine ⟨ε, hε, fun z hz s s' => ?_⟩
  let K : (Fin k → ℤ_[p]) → Prop := fun y => ∀ h : Fin R → F → ℤ_[p],
    (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) → ∑ i, y i * vertexFamilyJump c ωs xs h i = 0
  have hK : K (fun i => z i * ε s' - z s' * ε i) := by
    intro h hh
    have e1 := hz h hh
    have e2 := hε h hh
    have : ∑ i, (z i * ε s' - z s' * ε i) * vertexFamilyJump c ωs xs h i =
        (ε s' : ℤ_[p]) * ∑ i, z i * vertexFamilyJump c ωs xs h i -
          z s' * ∑ i, (ε i : ℤ_[p]) * vertexFamilyJump c ωs xs h i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, e1, e2]; ring
  have hdiv : ∀ y, K (fun i => (p : ℤ_[p]) * y i) → K y := by
    intro y hy h hh
    have e := hy h hh
    have : ∑ i, (p : ℤ_[p]) * y i * vertexFamilyJump c ωs xs h i = (p : ℤ_[p]) * ∑ i, y i * vertexFamilyJump c ωs xs h i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this] at e
    exact (mul_eq_zero.1 e).resolve_left (padicInt_natCast_prime_ne_zero p)
  have hm : ∀ y, K y → y s' = 0 → ∀ i, PadicInt.toZMod (y i) = 0 := by
    intro y hy h0 i
    have e := hmod y hy i s'
    rw [h0, map_zero, zero_mul] at e
    exact (mul_eq_zero.1 e).resolve_right (hub s')
  have := eq_zero_of_saturated_of_toZMod_eq_zero p K hdiv s' hm _ hK (by ring) s
  exact sub_eq_zero.1 this
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
