import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SmallPolynomials.LeafSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.ConnectionMatrixBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LevelZeroComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.DirectImageGrowth
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.DiscLatticeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.CoordinatesAndNorms

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
  AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly AbsoluteGrothendieck.ClosedSurfaceClasses.S AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices Filter Topology
open AbsoluteGrothendieck.TransportRankOne (IsPrimePowerTorsionPoint)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pa2_fin0_atEveryPrime (m : ℕ) (Z : LeafData₂AtEveryPrime p m) (lam ζ : Fin Z.M.h → ℂ_[p]) (μ0 μ : ℝ) (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ) (hL1 : Z.M.L1)
    (hμ0 : 0 < μ0) (hμ : μ0 < μ) (hS : Z.Small μ0) : Fin0AtEveryPrime Z lam ζ μ := by
  obtain ⟨W, hW⟩ := levelZeroModuleExists_holds_atEveryPrime (coordinateNormProperties_holds p) m Z lam ζ hd
  obtain ⟨W', hW'⟩ := directImageModuleExists_holds_atEveryPrime m Z lam ζ W hW
  exact returnToLevelZero_of_comparison_atEveryPrime (comparisonStatement_holds₂_atEveryPrime p) (coordinateNormProperties_holds p) m Z lam ζ W W' μ hd hW hW'
    (coordinateChangeSplitting_holds_atEveryPrime p (AbsoluteGrothendieck.DifferentialModuleFamily.productGroupConnectionSplitting_holds p) m Z W' μ0 μ hμ0 hμ hS hW'.1 (directImageBound_of_comparison_of_coordinateNorm_atEveryPrime (comparisonStatement_holds₂_atEveryPrime p) (coordinateNormProperties_holds p) m Z lam ζ W W' hW hW')
      (directImageBasis_of_comparisonStatement_atEveryPrime p (comparisonStatement_holds₂_atEveryPrime p) m Z lam ζ W W' hd hL1 hW hW') (leafAlmostInvariantFromLowLevel_holds₂_atEveryPrime p m Z))

theorem exists_radii_leafModule_acts_atEveryPrime (M : DatAtEveryPrime p) (lam ζ : Fin M.h → ℂ_[p]) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]) (hL1 : M.L1) (hζ : IsPrimePowerTorsionPoint p ζ) (hN : Matrix.vecMul lam M.N = 0)
    (hfix : ∀ σ ∈ M.act.G, semilinearSeriesAction₂ p M.act σ (OpenSubgroupModule.lg p lam) = OpenSubgroupModule.lg p lam) (hc0 : c ≠ 0)
    (hc : ∀ k, T0.WtF p M.act 1 (c k)) (hb : ∀ i, T0.WtF p M.act 0 (b i))
    (hind : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b))
    (hsep : ∀ a : Fin M.h → ℤ_[p], (∀ k, form (c k) a = 0) → ∀ i, form (b i) a = 0) (μ r1 : ℝ) (hμ : 0 < μ) :
    ∃ (Γ : Finset G.CC) (r : Fin (m + 1) → ℝ), (∀ i, r1 ≤ r i) ∧ Gen (M.bt G c b) r ∧
      (leafModuleAtEveryPrime p M lam ζ G.io (M.bt G c b)).Acts r Γ μ := by
  have hC := productCoordinatesExist_holds₂ p
  have hG := galoisTheoryStatement_holds₂_atEveryPrime p
  have H := pa2_fin0_atEveryPrime p
  obtain ⟨n, hζ⟩ := hζ
  obtain ⟨H', hH', hfx⟩ := exists_open_subgroup_fixing_and_trivial_mod_pow_atEveryPrime M hζ
  obtain ⟨w, hw⟩ : ∃ w : Fin m → ℤ, w = 0 := ⟨_, rfl⟩
  obtain ⟨m2, b2, w2, hT, hli, hB⟩ := exists_linearIndependent_append_forms_atEveryPrime M G c b w hc0 hc (by subst hw; exact hb) hind hsep H' hH'
  have hL : Lin G.io (M.bt G c (Fin.append b b2)) := ⟨hT.1, fun i => ⟨(hT.2.2 i).1, (hT.2.2 i).2.1⟩⟩
  obtain ⟨j, C, hnj, hC0, hCb, hQ⟩ := exists_inv_norm_coeff_one_le_bounds hL (half_pos hμ) n
  obtain ⟨B, hBw, hBle, hBH, heqv, htoA, hofA⟩ := hB j
  have hg : 0 < g := Nat.pos_of_ne_zero fun e => hc0 (by subst e; exact Subsingleton.elim _ _)
  obtain ⟨Y⟩ := hG M.p3 g G B.H0 hg B.H0_open
  choose τK hτ using exists_fractionEquiv_galois Y B.wt
  obtain ⟨r0, hr0⟩ := exists_tangentForm_ne_zero_atEveryPrime M hT 0
  obtain ⟨Q0⟩ := hC G.CC G.io _ _ _ hL
  obtain ⟨Q1⟩ := hC G.CC G.io _ _ _ (as_lin_lev hL j)
  have hn : 0 < ‖M.bt G c (Fin.append b b2) 0 (M.δ r0)‖ := norm_pos_iff.2 hr0
  obtain ⟨R, δ, hR, hδ, hgen, norms_le_uniformBound, h0, h1⟩ := as_radii hL j Q0 Q1
    (ε := min 1 (min (‖M.bt G c (Fin.append b b2) 0 (M.δ r0)‖ / 2 / C) (μ / 2 / C))) (by positivity)
  obtain ⟨Nx, ξ, hξ⟩ := as_reps (hL.2 0).2 j
  simp only [le_min_iff, le_div_iff₀ hC0] at hδ
  let Z : LeafData₂AtEveryPrime p (m + m2) :=
    { M := M, g := g, G := G, c := c, b := Fin.append b b2, w := Fin.append w w2, tan := hT, li := hli, j := j
      B := B, hw := hBw, H0_le := hBle, Y := Y, eqv := heqv Y, to_A := htoA, of_A := hofA, τK := τK, fieldAction_embedding := hτ
      r0 := r0, r0_ne := hr0, R := R, δ := δ, gen := hgen, big := norms_le_uniformBound
      dom := fun i => ((mul_le_mul_of_nonneg_left (hCb _ _) (hδ i).1.le).trans (hδ i).2.2.1).trans_lt
        (half_lt_self hn)
      δ_le := fun i => (hδ i).2.1, Q0 := Q0, Q1 := Q1, ρ0_ge := h0, ρ1_ge := h1, Nx := Nx, ξ := ξ, reps := hξ }
  rw [leafModule_eq_lfW_atEveryPrime, ← hw]
  exact exists_gen_radii_lfW_acts_atEveryPrime Z lam ζ b b2 w w2 rfl rfl hR (fun i => (hδ i).1) (H _ Z lam ζ (μ / 2) μ
    ⟨⟨n, hnj, hζ, fun σ hσ => hfx σ (hBH hσ)⟩, hN, hfix⟩ hL1 (half_pos hμ)
    (half_lt_self hμ) ⟨(hQ Q1).1, fun i =>
      (mul_le_mul_of_nonneg_left ((hQ Q1).2 i) (hδ i).1.le).trans (hδ i).2.2.2⟩) r1

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
