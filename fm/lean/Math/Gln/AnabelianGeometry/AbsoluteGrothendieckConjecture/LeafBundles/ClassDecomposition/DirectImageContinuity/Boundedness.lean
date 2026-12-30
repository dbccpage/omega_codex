import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageContinuity.ColumnExpansion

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
theorem rho_bdd {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (σ : N.H) :
    ∃ K : ℝ, ∀ w ∈ directImageSections N j r,
      pairVectorNorm N j r (directImageAction N j σ w) ≤ K * pairVectorNorm N j r w := by
  have hr0 := (radii_pos' hr).1
  refine ⟨∑ x, pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)), fun w hw => ?_⟩
  have hK : 0 ≤ ∑ x, pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)) :=
    Finset.sum_nonneg fun x _ => pairVectorNorm_nonneg N j r _
  rw [rho_expand N j σ hw]
  refine pairVectorNorm_sum_le N j hr0 Finset.univ _ (fun x _ y => ?_)
    (mul_nonneg hK (pairVectorNorm_nonneg N j r w)) fun x _ => ?_
  · exact (tateAlgebraEqualRadius Cp S.g r).mul_mem (act_mem_tateAlgebra_and_gaussNorm_eq hr (σ : G) (hw.1 x)).1
      (rho_col_mem N hW j hr σ x y)
  · calc pairVectorNorm N j r (Y.act σ (w x) • directImageAction N j σ (fun y => directImageIdempotent Y N j r y x))
        ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ (w x)) *
            pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)) :=
          pairVectorNorm_smul_le N j hr0 (act_mem_tateAlgebra_and_gaussNorm_eq hr (σ : G) (hw.1 x)).1
            (rho_col_mem N hW j hr σ x)
      _ = polyradiusGaussNorm (fun _ : Fin S.g => r) (w x) *
            pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)) := by
          rw [(act_mem_tateAlgebra_and_gaussNorm_eq hr (σ : G) (hw.1 x)).2]
      _ ≤ pairVectorNorm N j r w *
            ∑ x, pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)) :=
          mul_le_mul (polyradiusGaussNorm_le_pairVectorNorm N j r w x)
            (Finset.single_le_sum
              (f := fun x => pairVectorNorm N j r (directImageAction N j σ (fun y => directImageIdempotent Y N j r y x)))
              (fun x _ => pairVectorNorm_nonneg N j r _) (Finset.mem_univ x))
            (pairVectorNorm_nonneg N j r _) (pairVectorNorm_nonneg N j r w)
      _ = _ := mul_comm _ _

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
