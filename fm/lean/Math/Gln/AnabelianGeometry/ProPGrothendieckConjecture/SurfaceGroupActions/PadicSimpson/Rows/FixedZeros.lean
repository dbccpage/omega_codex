import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.LayerGroup

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem r2_fix {p g : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {S : NodalCurveWithGroup p Q g} {O : OpenNormalSubgroup Q} {G} (hG : S.IsLayerDualisingSection O.toSubgroup G) (f : Q) (v : Fin (S.r + 1)) :
    ∀ s ∈ layerSubgroup S v O.toSubgroup, s (G f v) = G f v := fun s a => by
  have := (hG.1 f v).1 _ (O.isNormal'.conj_mem _ a.2 f)
  rw [inv_mul_cancel_right] at this
  conv_lhs => rw [← this]
  exact (hG.1 f v).2.1 s a.1
theorem norm_corner_le_pow_dist_centre (hf : FieldNaturality) (gg : GG) (ze : ZeroOrderStatement) {p g h : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {S : NodalCurveWithGroup p Q g} {O : OpenNormalSubgroup Q} (x : Ix h → O) (hp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
    (U : S.SheetDatum O.toSubgroup) {α : Ix h → ℂ_[p]} {G} (ha : ‖α‖ ≤ 1) (hG : S.IsLayerDualisingSection O.toSubgroup G) (fo : S.CornerEqualsForm O.toSubgroup (fun i => x i) G α) (e : ℕ)
    (hv : U.V.valuation (G U.f U.v) ≤ U.V.valuation (S.t - S.X.c (S.X.ev U.V S.t)) ^ e) :
    ∀ W ∈ U.P, ‖S.cv 1 (NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α) U.f U.v W‖ * ‖U.ρ‖ ^ (e + 1) ≤ p ^ 12 * ‖S.X.ev W S.t - S.X.ev U.V S.t‖ ^ e := by
  have r0 : 0 < ‖U.ρ‖ := norm_pos_iff.2 U.ok.1
  have n : ∀ W ∈ U.P, ‖S.cv 1 (NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α) U.f U.v W‖ = ‖S.X.ev W (G U.f U.v)‖ := fun W w => by
    rw [fo _ _ W (mem_PP_compl_of_mem_Sp U.ok w)]; exact UniformSpace.Completion.norm_coe _
  intro W w
  have := ze p S.X h2 S.t S.B (layerSubgroup S U.v O.toSubgroup) U.V U.ρ U.b _ (p ^ 12 / ‖U.ρ‖) e
    (isUnramifiedContinuousRep_layerSubgroup S U.v O (n := 0) 1 1 (fun i => i.elim0) rfl fun _ _ _ _ => Subsingleton.elim _ _) (layerGroup_le_fx_singleton S U.v _) U.ok (r2_fix hG _ _) (hG.1 _ _).2.2.1 (fun W w => by
      rw [le_div_iff₀' r0, ← n W w]
      exact (radius_mul_norm_corner_le hf gg h2 x hp hs U α W w).trans (mul_le_of_le_one_right (by positivity) ha)) hv W w
  rw [div_mul_eq_mul_div, le_div_iff₀ r0] at this
  rwa [n W w, pow_succ, ← mul_assoc]

theorem lp_R2 : W0 → CocyclesWithGivenValues → FieldNaturality → CornerIsLinearForm → GG → ZeroOrderStatement → ReductionRowsStatement → R2 := by
  intro _ _ hf _ gg ze rw p _ _ h2
  obtain ⟨c, hc⟩ := rw p h2
  refine ⟨c, fun Q _ _ _ _ _ g h S O x hp hs hh U G α y ha a0 hG fo hy hv => ?_⟩
  obtain ⟨F, hF, -⟩ := hc Q g h S O x hp hs hh U α y 2 ha a0 hy (norm_corner_le_pow_dist_centre hf gg ze h2 x hp hs U ha hG fo 2 hv) two_pos
  exact ⟨F, by convert hF using 1; norm_num⟩
end ProPGrothendieck.PadicSimpsonCocycles
