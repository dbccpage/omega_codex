import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.FiniteOrbit

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem conjCyc_map_of_continuous₂ {F' : Type} [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] (φ : F →* F')
    (hφ : Continuous φ) {a b : F} (h : ConjCyc a b) : ConjCyc (φ a) (φ b) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨φ t, le_antisymm (grp_le_of_mem ?_) (grp_le_of_mem ?_)⟩
  · have := grp_map_mem φ hφ (ht ▸ grp_self b : b ∈ Cyc (t * a * t⁻¹))
    simpa [map_mul, map_inv] using this
  · have := grp_map_mem φ hφ (ht.symm ▸ grp_self (t * a * t⁻¹) : t * a * t⁻¹ ∈ Cyc b)
    simpa [map_mul, map_inv] using this

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem max_uniq (hP : ProP p F) (hM : MarkSys p α β x) {m1 m2 d : F} (h1 : MaxCyc m1)
    (h2 : MaxCyc m2) (hd : d ≠ 1) (hd1 : d ∈ Cyc m1) (hd2 : d ∈ Cyc m2) : Cyc m2 = Cyc m1 := by
  have hle : Cyc m2 ≤ Cyc m1 := by
    intro s hs
    refine (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.1 m1 s d h1 hd hd1 ?_
    have hc : s * d = d * s := as_comm hP hs hd2
    rw [hc, mul_inv_cancel_right]
    exact hd1
  exact le_antisymm hle (h2.2 _ hle)
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
