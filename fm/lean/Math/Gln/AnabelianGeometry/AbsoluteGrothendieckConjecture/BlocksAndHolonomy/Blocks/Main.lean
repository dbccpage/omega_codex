import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Blocks.Properties

namespace AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem blockAssembly_holds : BlockAssembly p := by
  intro hOM hOCC hPU hD hLB hRG hOC hNI hFI hCR hN hLA hIN hCl hX M g G c ζ b cnt L μ r hL hb hL1 hL2 hP hμ hG
  subst hL
  have hT : M.Tan G.io (M.bt G c ![ζ]) ![1, -(b : ℤ)] := hNI.1 M g 1 G c _ _ hP
  have hT0 : M.Tan G.io ![M.bt G c ![ζ] 0] ![1] := ⟨hT.1, rfl, fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact hT.2.2 0⟩
  have hln : M.ln G c = M.lf G.io ![M.bt G c ![ζ] 0] ![1] := by
    unfold Dat.ln Dat.at'
    congr 1
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  obtain ⟨wt, hLoc, hcnt⟩ := (hL2 G.CC G.io _ hT).2
  obtain ⟨x1, x2, x3, x4⟩ := hX M G.CC G.io _ b cnt _ _ μ r rfl hln hb hL1 hL2 hT hμ hG
  obtain ⟨-, -, -, ⟨XX, hXX⟩, c5, -⟩ := hCl M G.CC G.io _ _ _ μ hln hL1 hT0 hμ ⟨_, x1⟩
  obtain ⟨x5, l, x6⟩ := x4 XX hXX
  have := nicePlane_block_properties hOM hOCC hPU hD hLB hRG hOC hCR hN hLA hIN G.io (hFI g G) (M.at' G c ![ζ] ![-(b : ℤ)]) μ r wt
    ((M.ln G c).mul μ) XX l hb ⟨hT.1, fun i => (hT.2.2 i).2.1, hG.1⟩ rfl (hNI.2 M g G c ζ b r hb hP hG.1) hLoc
    (fun a => ⟨_, rfl⟩) x2 x3 hXX.2.2 (c5 XX hXX).1 x5 x6
  have e : (Finset.univ.filter fun k => wt k = b).card = cnt := hcnt
  rw [e] at this
  exact this

end
end AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
