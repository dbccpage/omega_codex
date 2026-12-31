import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.VertexExponentExistence

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups)
noncomputable section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} {x' : Fin n → F'}

theorem flag_exponent_eq_of_same_vertex (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x') (hK : IsRigidProfiniteGraph G) (hK' : IsRigidProfiniteGraph G') (T : F →* F')
    (hT : Continuous T) (τ : GraphFlag k n ≃ GraphFlag k' n) (v : Fin (G.r + 1)) (w : Fin (G'.r + 1))
    (hTD : ∀ d ∈ G.D v, T d ∈ G'.D w) (hτ : ∀ b : GraphFlag k n, G.vx b = v → G'.vx (τ b) = w) (μ : GraphFlag k n → ProfiniteInt₂)
    (hμ : ∀ b : GraphFlag k n, G.vx b = v → ∃ d ∈ G'.D w, PwA (G'.y (τ b)) (μ b) (d⁻¹ * T (G.y b) * d))
    {b1 b2 : GraphFlag k n} (h1 : G.vx b1 = v) (h2 : G.vx b2 = v) : μ b1 = μ b2 := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_exponent_at_vertex hS hK h1
  obtain ⟨u', hu'⟩ := exists_unit_exponent_at_vertex hS' hK' (hτ b1 h1)
  refine profiniteInt_ext_toZMod fun m => ?_
  let c : GraphFlag k' n → ZMod (m : ℕ) := fun b => (if b = τ b1 then 1 else 0) - (if b = τ b2 then 1 else 0)
  obtain ⟨l, hadd, hlin, hz⟩ := st_ell (hS'.1 w).1 (hS'.1 w).2.2.1 m (fun j => c (G'.ev w j).1) (by
    simp only [c, Finset.sum_sub_distrib]
    rw [st_sum_ev (G'.ev w) (hτ b1 h1) (fun _ => 1), st_sum_ev (G'.ev w) (hτ b2 h2) (fun _ => 1), sub_self])
  have hy' : ∀ b : GraphFlag k' n, G'.vx b = w → profiniteIntToZMod m u' * l (G'.y b) = c b := by
    intro b hb
    have hp := hu' ((G'.ev w).symm ⟨b, hb⟩)
    have h3 := hz ((G'.ev w).symm ⟨b, hb⟩)
    simp only [Equiv.apply_symm_apply] at hp h3
    rw [← hlin _ (hb ▸ G'.hy b) _ _ hp, h3]
  have hy : ∀ b : GraphFlag k n, G.vx b = v → profiniteIntToZMod m u' * l (T (G.y b)) = profiniteIntToZMod m (μ b) * c (τ b) := by
    intro b hb
    obtain ⟨d, hd, hp⟩ := hμ b hb
    rw [← st_add_conj hadd hd (hTD _ (hb ▸ G.hy b)), hlin _ (hτ b hb ▸ G'.hy (τ b)) _ _ hp, ← hy' _ (hτ b hb)]
    ring
  have hyD : ∀ b : GraphFlag k n, G.vx b = v → G.y b ∈ G.D v := fun b hb => hb ▸ G.hy b
  have hzz : ∀ j : Fin (G.nv v), profiniteIntToZMod m u' * l (T (G.z v j)) =
      profiniteIntToZMod m u * (profiniteIntToZMod m (μ (G.ev v j).1) * c (τ (G.ev v j).1)) := by
    intro j
    rw [hlin _ (hTD _ (hyD _ (G.ev v j).2)) _ _ (profinitePow_map T hT (hu j)), ← hy _ (G.ev v j).2]
    ring
  have hs := sum_additive_eq_zero_of_surface_relation (hS.1 v).2.2.1.1 (l := fun a => l (T a))
    (fun a ha b hb => by rw [map_mul]; exact hadd _ (hTD _ ha) _ (hTD _ hb))
  have h4 := congrArg (fun a => profiniteIntToZMod m u' * a) hs
  simp only [Finset.mul_sum, hzz, mul_zero] at h4
  rw [← Finset.mul_sum] at h4
  simp only [c, τ.injective.eq_iff, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h4
  rw [st_sum_ev (G.ev v) h1 fun b => profiniteIntToZMod m (μ b), st_sum_ev (G.ev v) h2 fun b => profiniteIntToZMod m (μ b), ← mul_sub] at h4
  exact sub_eq_zero.1 ((u.isUnit.map (profiniteIntToZMod m)).mul_right_eq_zero.1 h4)

theorem st_flip (hS : HasHyperbolicVertexGroups G x) (a : Fin k × Bool) :
    ∃ t : F, G.y (flip (Sum.inl a)) = t * (G.y (Sum.inl a))⁻¹ * t⁻¹ := by
  obtain ⟨e, _ | _⟩ := a
  · refine ⟨G.t e, ?_⟩
    show G.y (Sum.inl (e, true)) = _
    rw [eq_inv_of_mul_eq_one_right (hS.2.1 e)]
    group
  · refine ⟨(G.t e)⁻¹, ?_⟩
    show G.y (Sum.inl (e, false)) = _
    rw [← eq_inv_of_mul_eq_one_left (hS.2.1 e)]
    group
end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
