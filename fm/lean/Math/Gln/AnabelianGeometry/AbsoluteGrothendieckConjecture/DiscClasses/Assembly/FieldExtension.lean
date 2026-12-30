import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Representatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestriction

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.GaussPointSenTheory.Stmt
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC CC' : Type} [NontriviallyNormedField CC] [NontriviallyNormedField CC'] {m h : ℕ}
  (φ : CC →+* CC')

theorem map_exp_series (y : Fin (m + 1) → CC) : MvPowerSeries.map φ (ex y : PS m CC) = ex fun i => φ (y i) := by
  ext I
  rw [MvPowerSeries.coeff_map, OpenSubgroupModule.GaussPointLeaf.coeff_expSeries, OpenSubgroupModule.GaussPointLeaf.coeff_expSeries, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_div₀, map_pow, map_natCast]

theorem mvPowerSeries_map_euler (w : Fin (m + 1) → ℤ) (g : PS m CC) :
    MvPowerSeries.map φ (WeightedEulerOperator w g) = WeightedEulerOperator w (MvPowerSeries.map φ g) := by
  ext I
  rw [MvPowerSeries.coeff_map, OpenSubgroupModule.GaussPointLeaf.coeff_seriesEuler, OpenSubgroupModule.GaussPointLeaf.coeff_seriesEuler, map_mul, map_intCast,
    MvPowerSeries.coeff_map]

theorem map_HLe (hφ : ∀ x, ‖φ x‖ = ‖x‖) {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
    {g : PS m CC} {K : ℝ} (hg : HLe β r g K) : HLe (fun i a => φ (β i a)) r (MvPowerSeries.map φ g) K := by
  obtain ⟨T, v, rfl, hv⟩ := hg
  refine ⟨T, fun a => MvPowerSeries.map φ (v a), ?_, fun a ha => ⟨?_, fun I => ?_⟩⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_exp_series]
  · have h1 := (hv a ha).1
    unfold MvPowerSeries.IsRestricted at h1 ⊢
    simpa only [MvPowerSeries.coeff_map, hφ] using h1
  · rw [MvPowerSeries.coeff_map, hφ]
    exact (hv a ha).2 I

theorem map_onL (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    onL (φ.comp io) (fun i a => φ (β i a)) f = MvPowerSeries.map φ (onL io β f) := by
  unfold onL
  rw [MvPowerSeries.map_subst (OpenSubgroupModule.GaussPointLeaf.onL_hs β), MvPowerSeries.map_comp]
  simp only [map_sub, map_one, map_exp_series]
  rfl
end

theorem baseChangeOfParts_holds (p : ℕ) [Fact p.Prime] : BaseChangeOfParts p := by
  intro hSt hCh hSpl hTh hTr hCls M CC CC' _ _ _ _ _ _ _ _ io φ β w μ h1 hT hφ hμ hG _ x
  haveI := charZero_of_padicComplex_ringHom io
  haveI := charZero_of_padicComplex_ringHom (φ.comp io)
  obtain ⟨r, -, hr⟩ := hG 0
  obtain ⟨s1, -, -, q, v, γ, s3⟩ :=
    exists_horizontalCoordinates_split_generators hSt hCh hSpl hTh M CC io 0 β w r μ hT (fun j => j.elim0) (h1 CC io β w hT) hμ hr
  have hT' : M.Tan (φ.comp io) (fun i a => φ (β i a)) w := by
    refine ⟨fun y => by rw [RingHom.comp_apply, hφ, hT.1], hT.2.1, fun i => ⟨fun h0 => (hT.2.2 i).1 ?_, fun a => ?_,
      fun l => ?_⟩⟩
    · funext a
      exact φ.injective (by rw [Pi.zero_apply, map_zero]; exact congrFun h0 a)
    · simp only [RingHom.comp_apply, ← map_mul, ← map_sum]
      exact congrArg φ ((hT.2.2 i).2.1 a)
    · have := congrArg φ ((hT.2.2 i).2.2 l)
      simpa only [RingHom.comp_apply, map_mul, map_sum, map_intCast] using this
  have hg' : Gen (fun i a => φ (β i a)) r := fun i => by
    obtain ⟨a1, ⟨t, a2⟩, a3⟩ := hr.1 i
    exact ⟨a1, ⟨φ t, by rw [hφ, a2]⟩, fun a => by rw [hφ]; exact a3 a⟩
  have s1' := hSt M CC' (φ.comp io) 0 _ w r hT' (fun j => j.elim0) hg'
  have hC := good_cond hμ hr
  have hC' : Cond (M.lf (φ.comp io) (fun i a => φ (β i a)) w) μ r := ⟨hμ, hC.2.1, fun i => i.elim0⟩
  obtain ⟨⟨v', s3'⟩, s4⟩ := hTr CC CC' 0 0 _ _ _ (M.lf io β w) (M.lf (φ.comp io) (fun i a => φ (β i a)) w) r r μ φ
    (MvPowerSeries.map φ) s1 s1' hC hC' rfl hφ (fun _ => rfl) (MvPowerSeries.map_X φ 0)
    (fun c => MvPowerSeries.map_C φ c) (mvPowerSeries_map_euler φ w) (fun g K hg => map_HLe φ hφ hg)
    (fun i j => map_onL φ io β _) (fun i => map_onL φ io β _) (fun k i => map_onL φ io β _) q v γ s3
  have hr' := good_of_generators hTh s1' hC' s3'
  unfold LeafModule₂.mul
  rw [(hCls M CC' (φ.comp io) _ w _ μ rfl h1 hT' hμ ⟨r, hr'⟩).2.1 _ r _ (Classical.epsilon_spec ⟨r, hr'⟩) hr',
    (hCls M CC io β w _ μ rfl h1 hT hμ ⟨r, hr⟩).2.1 _ r _ (Classical.epsilon_spec ⟨r, hr⟩) hr, s4]

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
