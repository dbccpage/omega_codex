import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CuspExponents

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F}
  {x : Fin n → F}

theorem exists_padicPower_conj_flagCusp (hP : ProP p F) (hM : MarkSys p α β x) (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (b : GraphFlag k n) :
    ∃ (u : ℤ_[p]ˣ) (d : F), d ∈ G.D (G.vx b) ∧ IsPadicPower₄ p (G.y b) u (d⁻¹ * flagCusp G b * d) := by
  obtain ⟨hcl, hMv, hcyc⟩ := hS.1 (G.vx b)
  obtain ⟨d, hd, hC⟩ := hcyc ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  rw [Equiv.apply_symm_apply] at hC
  have hz1 : (flagCusp G b : F) ≠ 1 := by
    intro h1
    have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 hcl.isCompact
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hMv ((G.ev (G.vx b)).symm ⟨b, rfl⟩) 0
    rw [pow_zero, pow_one] at this
    exact this (Subtype.ext h1)
  obtain ⟨u, hu⟩ := exists_unit_padicPower_of_cyc_eq hP hM hz1 hC.symm
  refine ⟨u⁻¹, d, hd, ?_⟩
  have h2 := padicPower_conj d⁻¹ (padicPower_symm hu)
  rwa [inv_inv, show d⁻¹ * (d * G.y b * d⁻¹) * d = G.y b by group] at h2

theorem exists_padicPower_conj_leg (hP : ProP p F) (hM : MarkSys p α β x) (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (j : Fin n) :
    ∃ (u : ℤ_[p]ˣ) (t : F), IsPadicPower₄ p (G.y (Sum.inr j)) u (t * x j * t⁻¹) := by
  obtain ⟨t, ht⟩ := hS.2.2 j
  have hx1 : t * x j * t⁻¹ ≠ 1 := by
    intro h1
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hM j 0
    rw [pow_zero, pow_one] at this
    apply this
    rw [show x j = t⁻¹ * (t * x j * t⁻¹) * t by group, h1]; group
  obtain ⟨u, hu⟩ := exists_unit_padicPower_of_cyc_eq hP hM hx1 ht
  exact ⟨u⁻¹, t, padicPower_symm hu⟩

theorem character_padicPower {X : Type} [Group X] [TopologicalSpace X] {l : X → ℤ_[p]} (hl : IsHom p ⊤ l)
    {y w : X} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : l w = u * l y := by
  obtain ⟨e, he, he1, heu⟩ := h
  rw [← heu, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.phi_lin p hl e he u, he1]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
