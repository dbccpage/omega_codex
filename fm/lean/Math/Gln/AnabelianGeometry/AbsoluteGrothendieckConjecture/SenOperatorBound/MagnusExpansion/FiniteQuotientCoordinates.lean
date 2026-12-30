import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.CoordinateSpan
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem coordinatesContinuousSmallSpan_holds : CoordinatesContinuousSmallSpan p := by
  intro hyp224 _ F _ _ _ _ _ _ R0 b0 μ0 V j hF hb0 _ hVn hVo
  obtain ⟨e, he⟩ := hF V hVo hVn
  have : V.FiniteIndex := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h, s, hsV, hsN⟩ := exists_generators_le_closure_sup_open p b0 hF hb0 V
  obtain ⟨C, hC0, hC⟩ := @hyp224 F _ V hVn e h j he
  refine ⟨C, hC0, fun k N _ _ _ hN R b μ ν hb hμ hν => ?_⟩
  have hNo : IsOpen (N : Set F) := isOpen_subgroup_of_forall_isHom_dvd p V N k hVo hN
  have hNV : N ≤ V := fun v hv => ((hN v).1 hv).1
  have hcomm : ∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ N := by
    intro u hu v hv
    refine (hN _).2 ⟨V.mul_mem (V.mul_mem (V.mul_mem hu hv) (V.inv_mem hu)) (V.inv_mem hv), fun l hl => ?_⟩
    rw [hl.2 _ (V.mul_mem (V.mul_mem hu hv) (V.inv_mem hu)) _ (V.inv_mem hv),
      hl.2 _ (V.mul_mem hu hv) _ (V.inv_mem hu), hl.2 _ hu _ hv, isHom_map_inv₄ p hl u hu, isHom_map_inv₄ p hl v hv]
    have : l u + l v + -l u + -l v = 0 := by ring
    rw [this]; exact dvd_zero _
  have hpow : ∀ v ∈ V, v ^ p ^ k ∈ N := by
    intro v hv
    refine (hN _).2 ⟨V.pow_mem hv _, fun l hl => ?_⟩
    have hn : ∀ n : ℕ, l (v ^ n) = n * l v := by
      intro n
      induction n with
      | zero => simp [isHom_map_one₃ p hl]
      | succ n ih => rw [pow_succ, hl.2 _ (V.pow_mem hv n) _ hv, ih]; push_cast; ring
    rw [hn, Nat.cast_pow]
    exact dvd_mul_right _ _
  exact ⟨continuous_cosetMagnusCoordinate p hμ hν hNo, fun a l i ha => hC k N s inferInstance hNV hsV (hsN N hNo hNV) hcomm hpow
    (fun y => ν y i) (fun l hl hlen y => dif_cosetMagnusCoordinate_eq_zero p hμ hν i l hl hlen y) a l ha, span_range_cosetMagnusCoordinate_eq_top p hμ hν⟩

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
