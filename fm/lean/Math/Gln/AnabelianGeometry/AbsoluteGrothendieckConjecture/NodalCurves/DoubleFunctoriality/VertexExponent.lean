import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.ExponentUniqueness

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} {x' : Fin n → F'}

theorem flag_exponent_eq_of_vertex_eq (hS : G.Str p x) (hS' : G'.Str p x') (hK : G.IsMarkedGraph p x) (hK' : G'.IsMarkedGraph p x') (T : F →* F')
    (hT : Continuous T) (τ : GraphFlag k n ≃ GraphFlag k' n) (v : Fin (G.r + 1)) (w : Fin (G'.r + 1))
    (hTD : ∀ d ∈ G.D v, T d ∈ G'.D w) (hτ : ∀ b : GraphFlag k n, G.vx b = v → G'.vx (τ b) = w) (μ : GraphFlag k n → ℤ_[p])
    (hμ : ∀ b : GraphFlag k n, G.vx b = v → ∃ d ∈ G'.D w, IsPadicPower₄ p (G'.y (τ b)) (μ b) (d⁻¹ * T (G.y b) * d))
    {b1 b2 : GraphFlag k n} (h1 : G.vx b1 = v) (h2 : G.vx b2 = v) : μ b1 = μ b2 := by
  classical
  obtain ⟨⟨u, hu⟩, -⟩ := hK
  obtain ⟨⟨u', hu'⟩, -⟩ := hK'
  let c : GraphFlag k' n → ℤ_[p] := fun b => (if b = τ b1 then 1 else 0) - (if b = τ b2 then 1 else 0)
  obtain ⟨l, hadd, hlin, hz⟩ := fn_ell (hS'.1 w).1 (hS'.1 w).2.1 (fun j => c (G'.ev w j).1) (by
    simp only [c, Finset.sum_sub_distrib]
    rw [fn_sum_ev (G'.ev w) (hτ b1 h1) (fun _ => 1), fn_sum_ev (G'.ev w) (hτ b2 h2) (fun _ => 1), sub_self])
  have hy' : ∀ b : GraphFlag k' n, G'.vx b = w → (u' w : ℤ_[p]) * l (G'.y b) = c b := by
    intro b hb
    obtain ⟨d, hd, hp⟩ := hu' w ((G'.ev w).symm ⟨b, hb⟩)
    have h3 := hz ((G'.ev w).symm ⟨b, hb⟩)
    simp only [Equiv.apply_symm_apply] at hp h3
    rw [← hlin _ (hb ▸ G'.hy b) _ _ hp, fn_add_conj hadd hd (G'.z w _).2, h3]
  have hy : ∀ b : GraphFlag k n, G.vx b = v → (u' w : ℤ_[p]) * l (T (G.y b)) = μ b * c (τ b) := by
    intro b hb
    obtain ⟨d, hd, hp⟩ := hμ b hb
    rw [← fn_add_conj hadd hd (hTD _ (hb ▸ G.hy b)), hlin _ (hτ b hb ▸ G'.hy (τ b)) _ _ hp, ← hy' _ (hτ b hb)]
    ring
  have hyD : ∀ b : GraphFlag k n, G.vx b = v → G.y b ∈ G.D v := fun b hb => hb ▸ G.hy b
  have hzz : ∀ j : Fin (G.nv v), (u' w : ℤ_[p]) * l (T (G.z v j)) =
      u v * (μ (G.ev v j).1 * c (τ (G.ev v j).1)) := by
    intro j
    obtain ⟨d, hd, hp⟩ := hu v j
    have h3 := hlin _ (hTD _ (hyD _ (G.ev v j).2)) _ _ (padicPower_map T hT hp)
    rw [map_mul, map_mul, map_inv, fn_add_conj hadd (hTD _ hd) (hTD _ (G.z v j).2)] at h3
    rw [h3, ← hy _ (G.ev v j).2]
    ring
  have hs := fn_relsum (hS.1 v).2.1.2.2.1 (l := fun a => l (T a))
    (fun a ha b hb => by rw [map_mul]; exact hadd _ (hTD _ ha) _ (hTD _ hb))
  have h4 := congrArg (fun a => (u' w : ℤ_[p]) * a) hs
  simp only [Finset.mul_sum, hzz, mul_zero] at h4
  rw [← Finset.mul_sum] at h4
  simp only [c, τ.injective.eq_iff, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h4
  rw [fn_sum_ev (G.ev v) h1 μ, fn_sum_ev (G.ev v) h2 μ, ← mul_sub] at h4
  exact sub_eq_zero.1 ((Units.mul_right_eq_zero _).1 h4)
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
