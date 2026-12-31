import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageContinuity.Boundedness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageContinuity.Columns

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ)

include hW in
theorem eventually_norm_directImageAction_sub_le {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : N.H in 𝓝 1, pairVectorNorm N j r (directImageAction N j σ w - w) ≤ ε := by
  have hr0 := (radii_pos' hr).1
  by_cases h0 : N.B.e r = 0
  · have hw0 := eq_zero_of_mem_directImageSections N hW j hr h0 hw
    refine Filter.Eventually.of_forall fun σ => ?_
    rw [hw0, map_zero, sub_zero, pairVectorNorm_zero]
    exact hε.le
  have hS : 0 ≤ ∑ x, pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x) :=
    Finset.sum_nonneg fun x _ => pairVectorNorm_nonneg N j r _
  have hM : 0 < ∑ x, pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x) + 1 := by linarith
  have hW1 : 0 < pairVectorNorm N j r w + 1 := by linarith [pairVectorNorm_nonneg N j r w]
  have hact : ∀ᶠ σ : N.H in 𝓝 1, ∀ x, polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act (σ : G) (w x) - w x) ≤
      ε / (∑ x, pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x) + 1) :=
    Filter.eventually_all.2 fun x => eventually_gaussNorm_act_sub_le N hr h0 (hw.1 x) (div_pos hε hM)
  have hcol : ∀ᶠ σ : N.H in 𝓝 1, ∀ x, pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) -
      (fun y => directImageIdempotent Y N j r y x)) ≤ min 1 (ε / (pairVectorNorm N j r w + 1)) :=
    Filter.eventually_all.2 fun x => eventually_norm_directImageAction_column_sub_le N hW j hr x (lt_min one_pos (div_pos hε hW1))
  filter_upwards [hact, hcol] with σ hσa hσc
  have e1 := rho_expand N j σ hw
  have e2 := w_expand N j hw
  have hsum : directImageAction N j σ w - w = ∑ x, ((Y.act σ (w x) - w x) •
      directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) + w x •
        (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) - (fun y => directImageIdempotent Y N j r y x))) := by
    calc directImageAction N j σ w - w = (∑ x, Y.act σ (w x) • directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)) -
          ∑ x, w x • (fun y => directImageIdempotent Y N j r y x) := by rw [← e1, ← e2]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sub_smul, smul_sub]
          abel
  rw [hsum]
  have hcm : ∀ x y, directImageIdempotent Y N j r y x ∈ tateAlgebraEqualRadius Cp S.g r := fun x y => directImageIdempotent_mem N hW j hr y x
  have hRm := rho_col_mem N hW j hr σ
  have ham : ∀ x, Y.act σ (w x) - w x ∈ tateAlgebraEqualRadius Cp S.g r := fun x =>
    (tateAlgebraEqualRadius Cp S.g r).sub_mem (act_mem_tateAlgebra_and_gaussNorm_eq hr (σ : G) (hw.1 x)).1 (hw.1 x)
  refine pairVectorNorm_sum_le N j hr0 Finset.univ _ (fun x _ y => ?_) hε.le fun x _ => ?_
  · exact (tateAlgebraEqualRadius Cp S.g r).add_mem ((tateAlgebraEqualRadius Cp S.g r).mul_mem (ham x) (hRm x y))
      ((tateAlgebraEqualRadius Cp S.g r).mul_mem (hw.1 x) ((tateAlgebraEqualRadius Cp S.g r).sub_mem (hRm x y) (hcm x y)))
  have hdm : ∀ y, (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) - (fun y => directImageIdempotent Y N j r y x)) y ∈
      tateAlgebraEqualRadius Cp S.g r := fun y => (tateAlgebraEqualRadius Cp S.g r).sub_mem (hRm x y) (hcm x y)
  have hR : pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)) ≤
      ∑ x, pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x) + 1 := by
    have e : directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) = (fun y => directImageIdempotent Y N j r y x) +
        (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) - (fun y => directImageIdempotent Y N j r y x)) := by abel
    rw [e]
    refine (pairVectorNorm_add_le_max N j hr0 (hcm x) hdm).trans (max_le ?_ ?_)
    · have := Finset.single_le_sum (f := fun x => pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x))
        (fun x _ => pairVectorNorm_nonneg N j r _) (Finset.mem_univ x)
      linarith
    · linarith [(hσc x).trans (min_le_left _ _)]
  refine (pairVectorNorm_add_le_max N j hr0 (fun y => (tateAlgebraEqualRadius Cp S.g r).mul_mem (ham x) (hRm x y))
    (fun y => (tateAlgebraEqualRadius Cp S.g r).mul_mem (hw.1 x) (hdm y))).trans (max_le ?_ ?_)
  · refine (pairVectorNorm_smul_le N j hr0 (ham x) (hRm x)).trans ?_
    calc polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ (w x) - w x) *
          pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x))
        ≤ ε / (∑ x, pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x) + 1) *
            (∑ x, pairVectorNorm N j r (fun y => directImageIdempotent Y N j r y x) + 1) :=
          mul_le_mul (hσa x) hR (pairVectorNorm_nonneg N j r _) (div_pos hε hM).le
      _ = ε := div_mul_cancel₀ ε hM.ne'
  · refine (pairVectorNorm_smul_le N j hr0 (hw.1 x) hdm).trans ?_
    calc polyradiusGaussNorm (fun _ : Fin S.g => r) (w x) *
          pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) - (fun y => directImageIdempotent Y N j r y x))
        ≤ (pairVectorNorm N j r w + 1) * (ε / (pairVectorNorm N j r w + 1)) :=
          mul_le_mul (by linarith [polyradiusGaussNorm_le_pairVectorNorm N j r w x]) ((hσc x).trans (min_le_right _ _))
            (pairVectorNorm_nonneg N j r _) hW1.le
      _ = ε := mul_div_cancel₀ ε hW1.ne'

theorem rhoTop_thm (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (H' : Subgroup G)
    (hH : H' ≤ N.H) : directImageActionContinuous N j H' hH := by
  intro r hr
  refine ⟨fun σ => rho_bdd N hW j hr σ, fun w hw ε hε => ?_⟩
  have hc : Continuous (fun σ : H' => (⟨(σ : G), hH σ.2⟩ : N.H)) :=
    continuous_subtype_val.subtype_mk _
  have ht : Filter.Tendsto (fun σ : H' => (⟨(σ : G), hH σ.2⟩ : N.H)) (𝓝 1) (𝓝 1) := hc.tendsto 1
  exact ht.eventually (eventually_norm_directImageAction_sub_le N hW j hr hw hε)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
