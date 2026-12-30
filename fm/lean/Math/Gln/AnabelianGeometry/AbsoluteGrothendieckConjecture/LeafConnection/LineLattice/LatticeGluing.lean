import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.Statement

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem nn_glue (hF : LatticeBasisModWZero p) (hL : StableLatticeExists p) : LineLatticeStatement p := by
  intro M CC _ _ _ _ io β w L r hLf hL1 hT hG
  obtain ⟨a, N, hN, hna⟩ := hL M CC io β w L r hLf hL1 hT hG
  obtain ⟨x, hxN, hind, hspan⟩ := hF M CC io β w L r hLf hL1 hT hG a N hN
  obtain ⟨_, _, hW1, hin⟩ := hN
  have hv : ∀ k i, ∃ g ∈ HolomorphicFunctions β r, (sK 0 CC ^ a • x k) i = ik g := fun k => (hW1 _ (hxN k)).2
  choose v hvH hv using hv
  have hB : ∀ k, ∃ y : Fin M.n → PS 0 CC, (∀ l, y l ∈ HolomorphicFunctions β r) ∧
      L.na (x k) - ∑ l, (ik (y l) : LeafSeriesFractionField 0 CC) • x l ∈ L.W0 := by
    intro k
    obtain ⟨φ, hφ, hφ0⟩ := hna _ (hxN k)
    obtain ⟨y, hy, hy0⟩ := hspan φ hφ
    refine ⟨y, hy, ?_⟩
    have := L.W0.add_mem hφ0 hy0
    simpa [sub_add_sub_cancel] using this
  choose B hBH hB0 using hB
  refine ⟨a, v, fun k l => B l k, x, fun k i => ⟨hvH k i, ?_⟩, fun k l => hBH l k, fun k => (hW1 _ (hxN k)).1,
    hind, hB0, ?_⟩
  · have := hv k i
    simpa [Pi.smul_apply, smul_eq_mul] using this
  · intro ψ hψ hψ1
    exact hspan _ (hin ψ hψ hψ1)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
