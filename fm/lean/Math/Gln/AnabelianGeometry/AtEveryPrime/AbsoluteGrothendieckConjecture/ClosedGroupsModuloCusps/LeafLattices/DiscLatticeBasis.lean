import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.DiscLatticeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.LineBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.TorsionLineLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.LevelFractions

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis AbsoluteGrothendieck.ClosedSurfaceClasses.S
  MvPowerSeries
open AbsoluteGrothendieck.TransportRankOne (IsPrimePowerTorsionPoint)

noncomputable section

theorem directImageBasis_of_comparisonStatement_atEveryPrime (p : ℕ) [Fact p.Prime] (hC : ComparisonStatementAtEveryPrime p) : DirectImageBasisLatticeAtEveryPrime p := by
  classical
  intro m Z lam ζ W W' hS hL hW hW' n
  obtain ⟨ψ, B, g, f, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_line_basis_common_denominator_atEveryPrime Z (latticeOnTorsionLine_holds_atEveryPrime p) hS W hL hW n
  obtain ⟨C0, hC0⟩ := (hC m Z n ⊤ fun _ => Or.inl rfl).2
  choose u hu hu' using fun k i l => hC0 _ (character_mul_holomorphic_specialize_atEveryPrime Z n i (h8 k l).1 (h8 k l).2.1).1 (character_mul_holomorphic_specialize_atEveryPrime Z n i (h8 k l).1 (h8 k l).2.1).2
  choose U hU hU' using fun l k i => hC0 _ (character_mul_holomorphic_specialize_atEveryPrime Z n i (h4 l k).1 (h4 l k).2).1 (character_mul_holomorphic_specialize_atEveryPrime Z n i (h4 l k).1 (h4 l k).2).2
  have g0 : (ik g : LeafSeriesFractionField m Z.G.CC) ≠ 0 := toFraction_ne_zero h7
  set Y : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC := fun i => ik (br (zb ⊤ Z.β) (Z.ξ i)) with hY
  let b : Fin (Z.M.n * Z.Nx) → Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC := fun J I =>
    ik (u (finProdFinEquiv.symm J).1 (finProdFinEquiv.symm J).2 (finProdFinEquiv.symm I).1
      (finProdFinEquiv.symm I).2) / ik g
  have hbF : ∀ J I, b J I ∈ subringFractionField (levelHolomorphicRingAtEveryPrime Z n) := fun J I =>
    div_mem (toFraction_mem_levelFractions _ (hu' _ _ _ _).1) (toFraction_mem_levelFractions _ h5)
  have hsm : ∀ k i, characterCombinationMapAtEveryPrime Z (b (finProdFinEquiv (k, i))) = Y i • ψ k := by
    intro k i
    funext l
    show ∑ i', ik (br (zb ⊤ Z.β) (Z.ξ i')) * b _ (finProdFinEquiv (l, i')) = Y i * ψ k l
    simp only [b, Equiv.symm_apply_apply, ← mul_div_assoc, ← Finset.sum_div, ← map_mul, ← map_sum, ← hu]
    rw [map_mul, ← (h8 k l).2.2, ← mul_assoc, mul_div_cancel_right₀ _ g0]
  have hsum : ∀ c : Fin (Z.M.n * Z.Nx) → LeafSeriesFractionField m Z.G.CC,
      characterCombinationMapAtEveryPrime Z (∑ J, c J • b J) = ∑ k, (∑ i, Y i * c (finProdFinEquiv (k, i))) • ψ k := by
    intro c
    rw [map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hsm, smul_smul, mul_comm]
  let B' : Matrix (Fin (Z.M.n * Z.Nx)) (Fin (Z.M.n * Z.Nx)) (PS m Z.G.CC) := fun I J =>
    U (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1 (finProdFinEquiv.symm J).2 (finProdFinEquiv.symm I).2 +
      if I = J then C (Z.β 0 (Z.ξ (finProdFinEquiv.symm J).2)) else 0
  have hB' : ∀ I J, B' I J ∈ levelHolomorphicRingAtEveryPrime Z n := fun I J => (levelHolomorphicRingAtEveryPrime Z n).add_mem (hU' _ _ _ _).1 (by
    split_ifs
    · exact ⟨_, HLe_C (additiveForm_apply_zero (levelExponent_map_add_atEveryPrime Z)) _⟩
    · exact zero_mem _)
  refine ⟨b, B', ?_, fun J => ⟨?_, fun I => ?_⟩, fun I J => ⟨hB' I J, ?_⟩, fun J => ?_⟩
  · let F := subringFractionField (levelHolomorphicRingAtEveryPrime Z n)
    refine (linearIndependent_algebraMap_comp_iff (R := F) (S := LeafSeriesFractionField m Z.G.CC)
      (v := fun J I => (⟨b J I, hbF J I⟩ : F))).2 (Fintype.linearIndependent_iff.2 fun c hc J => ?_)
    have e1 : ∑ J, (c J : LeafSeriesFractionField m Z.G.CC) • b J = 0 := by
      funext I
      have e2 := congrArg (fun z : F => (z : LeafSeriesFractionField m Z.G.CC)) (congrFun hc I)
      simpa using e2
    have e3 := hsum fun J => (c J : LeafSeriesFractionField m Z.G.CC)
    rw [e1, map_zero] at e3
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective J
    exact Subtype.ext (coeff_eq_zero_of_sum_character_mul_atEveryPrime Z n hC (fun i => (c (finProdFinEquiv (k, i)) : LeafSeriesFractionField m Z.G.CC)) (fun i => (c _).2)
      (Fintype.linearIndependent_iff.1 h1 _ e3.symm k) i)
  · obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective J
    refine characterCombinationMap_injOn_fractions_atEveryPrime Z n hC (mulVec_mem_subringFractionField_atEveryPrime Z n W' W'.e W'.e_mem (hbF _)) (hbF _) ((hW'.2 ⊤ _).1.trans ?_)
    have e := hsm k i
    rw [e, show Z.sm ⊤ (b (finProdFinEquiv (k, i))) = _ from e, Matrix.mulVec_smul, h2 k]
  · refine ⟨_ / Z.Q1.nu (rd p Z.R Z.δ n ⊤) g, _, g, (hu' _ _ _ _).1, h5, (hu' _ _ _ _).2.1, h6, h7,
      div_mul_cancel₀ _ g0, (div_mul_cancel₀ _ (levelCoordinateNorm_pos_atEveryPrime Z n h5 h7).ne').ge⟩
  · rw [specialize_add, (hU' _ _ _ _).2.1]
    congr 1
    split_ifs
    · rw [specialize_eq_twist, seriesTwist_C]; rfl
    · rw [← specializeRingHom_apply, map_zero]
  · obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective J
    refine characterCombinationMap_injOn_fractions_atEveryPrime Z n hC (connection_mem_subringFractionField_atEveryPrime Z n W' (hbF _)) (fun I => ?_) ((hW'.2 ⊤ _).2.trans ?_)
    · rw [Finset.sum_apply]
      exact sum_mem fun J _ => mul_mem (toFraction_mem_levelFractions _ (hB' _ _)) (hbF _ _)
    · rw [show Z.sm ⊤ (b (finProdFinEquiv (k, i))) = _ from hsm k i, hsum, hY, nabla_br_smul_atEveryPrime, h3, smul_add,
        Finset.smul_sum, add_comm]
      simp only [B', Equiv.symm_apply_apply, map_add, mul_add, Finset.sum_add_distrib, add_smul, ← map_mul,
        ← map_sum, ← hU, smul_smul, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      congr 1
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
      simp

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
