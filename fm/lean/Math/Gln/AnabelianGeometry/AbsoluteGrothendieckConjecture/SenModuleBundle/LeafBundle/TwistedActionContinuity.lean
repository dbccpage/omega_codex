import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.CocycleContinuity

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem eventually_vectorGaussNorm_twistedAction_sub_le (D : senModuleData S L Y) (hA : isGaussBoundedSeriesAction Y) (hDs : leafDerivationBounded Y)
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {w : Fin (D.R + D.R) → S.PS}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : G), σ ∈ D.H →
      vectorGaussNorm r (senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) w - w) ≤ ε := by
  have hr0 := (radii_pos' hr).1
  obtain ⟨K, hK0, hK⟩ := hDs r hr
  set V := vectorGaussNorm r w with hV
  have hV0 : 0 ≤ V := vectorGaussNorm_nonneg₄ r w
  set B := 2 * (1 + K) with hBdef
  have hBpos : 0 < B := by positivity
  set η := min 1 (ε / (B * (V + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : B * η * V ≤ ε := by
    have h1 : η ≤ ε / (B * (V + 1)) := min_le_right _ _
    have h2 : B * η ≤ ε / (V + 1) := by
      calc B * η ≤ B * (ε / (B * (V + 1))) := mul_le_mul_of_nonneg_left h1 hBpos.le
        _ = ε / (V + 1) := by field_simp
    calc B * η * V ≤ ε / (V + 1) * V := mul_le_mul_of_nonneg_right h2 hV0
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  have hU := D.U_cont r hr η hη0
  have hc : ∀ᶠ σ in 𝓝 (1 : G), ‖chiInvScalar S σ - 1‖ ≤ η := by
    have := (chiInv_tendsto S).eventually (Metric.closedBall_mem_nhds (1 : Cp) hη0)
    filter_upwards [this] with σ hσ
    rwa [dist_eq_norm] at hσ
  have hact : ∀ᶠ σ in 𝓝 (1 : G), ∀ i,
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ (w i) - w i) ≤ ε :=
    Filter.eventually_all.2 fun i => hA.2.2.2.2.2 r hr (w i) (hw i) ε hε
  filter_upwards [hU, hc, hact] with σ hσU hσc hσa hσ
  have hx : ∀ i, Y.act σ (w i) ∈ tateAlgebraEqualRadius Cp S.g r := fun i => (hA.2.2.2.2.1 r hr σ (w i) (hw i)).1
  have hxV : vectorGaussNorm r (fun i => Y.act σ (w i)) ≤ V :=
    vectorGaussNorm_le_of_forall_le₄ hV0 fun i =>
      (hA.2.2.2.2.1 r hr σ (w i) (hw i)).2.trans (gauss_le_vnorm r w i)
  have hent := norm_twistedCocycleMatrix_sub_one_le D hr hK0 hK hσ hη0.le hη1 (hσU hσ) hσc
  have heq : senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) w - w =
      (twistedCocycleMatrix D σ - 1).mulVec (fun i => Y.act σ (w i)) + ((fun i => Y.act σ (w i)) - w) := by
    rw [senBlockSemilinearAction, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [heq]
  have hm1 : ∀ i, (twistedCocycleMatrix D σ - 1).mulVec (fun i => Y.act σ (w i)) i ∈ tateAlgebraEqualRadius Cp S.g r :=
    mulVec_mem_tateAlgebraEqualRadius (fun i j => (hent i j).1) hx
  have hm2 : ∀ i, ((fun i => Y.act σ (w i)) - w) i ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun i => (tateAlgebraEqualRadius Cp S.g r).sub_mem (hx i) (hw i)
  refine (vnorm_add_le hr0 hm1 hm2).trans (max_le ?_ ?_)
  · refine (vnorm_mulVec_le hr0 (fun i j => (hent i j).1) (by positivity)
      (fun i j => (hent i j).2) hx).trans ?_
    calc 2 * (1 + K) * η * vectorGaussNorm r (fun i => Y.act σ (w i)) ≤ 2 * (1 + K) * η * V :=
          mul_le_mul_of_nonneg_left hxV (by positivity)
      _ ≤ ε := hηε
  · exact vectorGaussNorm_le_of_forall_le₄ hε.le fun i => hσa i

end

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂
