import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.Components

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem prod_rad_pow_pos (I : Fin S.g →₀ ℕ) : 0 < I.prod (S.rad · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (aedeca_rad_pos S i) _

theorem hasGaussNorm_of_mem_OP {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    MvPowerSeries.HasGaussNorm (fun x : Cp => ‖x‖) S.rad f :=
  Filter.Tendsto.bddAbove_range_of_cofinite (Subring.mem_inf.1 hf).1

theorem norm_coeff_mul_prod_rad_le_gauss {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (I : Fin S.g →₀ ℕ) :
    ‖coeff I f‖ * I.prod (S.rad · ^ ·) ≤ S.gauss f :=
  MvPowerSeries.le_gaussNorm _ _ _ (hasGaussNorm_of_mem_OP S hf) I

theorem OP_lim (g : ℕ → S.PS) (hg : ∀ m, g m ∈ S.PolydiscTateAlgebra ⊤) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hC : ∀ m m', m ≤ m' → S.gauss (g m' - g m) ≤ δ m) :
    ∃ F ∈ S.PolydiscTateAlgebra ⊤, ∀ m, S.gauss (F - g m) ≤ δ m := by
  have hδ0 : ∀ m, 0 ≤ δ m := fun m => by
    have h := hC m m le_rfl
    rw [sub_self, W4Base.gauss, MvPowerSeries.gaussNorm_zero _ _ norm_zero] at h
    exact h
  have hcb : ∀ m m' I, m ≤ m' →
      ‖coeff I (g m') - coeff I (g m)‖ * I.prod (S.rad · ^ ·) ≤ δ m := by
    intro m m' I hmm
    rw [← map_sub]
    exact (norm_coeff_mul_prod_rad_le_gauss S (sub_mem (hg m') (hg m)) I).trans (hC m m' hmm)
  have hcs : ∀ I, CauchySeq fun m => coeff I (g m) := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hw := prod_rad_pow_pos S I
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hδ.eventually (gt_mem_nhds (mul_pos hε hw))))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have h := hcb N m I hm
    have h2 := hN N le_rfl
    have h3 : ‖coeff I (g m) - coeff I (g N)‖ * I.prod (S.rad · ^ ·) < ε * I.prod (S.rad · ^ ·) :=
      lt_of_le_of_lt h h2
    exact lt_of_mul_lt_mul_right h3 hw.le
  choose c hc using fun I => cauchySeq_tendsto_of_complete (hcs I)
  set F : S.PS := fun I => c I with hF
  have hFI : ∀ I, coeff I F = c I := fun I => rfl
  have hbound : ∀ m I, ‖coeff I F - coeff I (g m)‖ * I.prod (S.rad · ^ ·) ≤ δ m := by
    intro m I
    have hw := prod_rad_pow_pos S I
    rw [← le_div_iff₀ hw, hFI]
    have ht : Tendsto (fun m' => ‖coeff I (g m') - coeff I (g m)‖) atTop
        (𝓝 ‖c I - coeff I (g m)‖) := ((hc I).sub_const _).norm
    refine le_of_tendsto ht (eventually_atTop.2 ⟨m, fun m' hm' => ?_⟩)
    rw [le_div_iff₀ hw]
    exact hcb m m' I hm'
  refine ⟨F, Subring.mem_inf.2 ⟨?_, fun I => Subfield.mem_top _⟩, fun m => ?_⟩
  · show MvPowerSeries.IsRestricted S.rad F
    unfold MvPowerSeries.IsRestricted
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := (eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε)))
    have hgm : MvPowerSeries.IsRestricted S.rad (g m) := (Subring.mem_inf.1 (hg m)).1
    unfold MvPowerSeries.IsRestricted at hgm
    rw [Metric.tendsto_nhds] at hgm
    filter_upwards [hgm ε hε] with I hI
    rw [Real.dist_eq, sub_zero] at hI ⊢
    have hw := (prod_rad_pow_pos S I).le
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) hw)] at hI ⊢
    calc ‖coeff I F‖ * I.prod (S.rad · ^ ·)
        ≤ max ‖coeff I F - coeff I (g m)‖ ‖coeff I (g m)‖ * I.prod (S.rad · ^ ·) := by
          gcongr
          have := IsUltrametricDist.norm_add_le_max (coeff I F - coeff I (g m)) (coeff I (g m))
          rwa [sub_add_cancel] at this
      _ = max (‖coeff I F - coeff I (g m)‖ * I.prod (S.rad · ^ ·))
            (‖coeff I (g m)‖ * I.prod (S.rad · ^ ·)) := max_mul_of_nonneg _ _ hw
      _ < ε := max_lt (lt_of_le_of_lt (hbound m I) (hm m le_rfl)) hI
  · rw [W4Base.gauss, MvPowerSeries.gaussNorm]
    refine Real.iSup_le (fun I => ?_) (hδ0 m)
    rw [map_sub]
    exact hbound m I

theorem snorm_dom {y z : S.Ainf} (hy : y ∈ tateRepresentableSubring S) (hz : z ∈ tateRepresentableSubring S)
    (h : S.snorm z < S.snorm y) : S.snorm (y + z) = S.snorm y := by
  have hyz : y + z ∈ tateRepresentableSubring S := add_mem hy hz
  refine le_antisymm ((snorm_add_le S hy hz).trans (max_le le_rfl h.le)) ?_
  have e : y = (y + z) + -z := by ring
  have h1 := snorm_add_le S hyz (neg_mem hz)
  rw [← e, snorm_neg] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
