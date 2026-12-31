import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ActionDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageBound.ColumnIterates

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem bound_thm (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) : directImageConnectionBound N j := by
  refine ⟨max ((p : ℝ) ^ (1 / 2 : ℝ)) (N.la0 * ‖invScaledConstant Y j‖), fun la hla r hr w hw => ?_⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hla1 : (p : ℝ) ^ (1 / 2 : ℝ) < la := lt_of_le_of_lt (le_max_left _ _) hla
  have hla2 : N.la0 * ‖invScaledConstant Y j‖ < la := lt_of_le_of_lt (le_max_right _ _) hla
  have hlapos : 0 < la := lt_trans (Real.rpow_pos_of_pos hp0 _) hla1
  have hr0 : 0 < r := (radii_pos' hr).1
  have hrinv : 1 / r ≤ la := by
    refine le_trans ?_ hla1.le
    have h := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp0 (-(1 / 2 : ℝ))) hr.1
    calc 1 / r ≤ 1 / (p : ℝ) ^ (-(1 / 2 : ℝ)) := h
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg hp0.le, one_div, inv_inv]
  have hleibB := leib_bound (C' := Cp) (g := S.g) hr0 hrinv (directImageConnection Y N j) (vectorFieldDerivation Y.gc)
    (directImageSections N j r) (fun v hv => hv.1) (fun v hv => directImageConnection_mem N hW j hr hv.1 hv.2)
    (fun f v hv => directImageConnection_leib N hW j hr f hv.2)
    (fun f hf => (star_thm (S := S) (L := L) (Y := Y) (seriesActionHom Y) (fun _ _ => rfl)).2.2.2.2.2.2 r hr f hf)
  choose K hK0 hKb using fun l => directImageConnection_iterate_column_bound N hW j hr l hlapos hla2
  have hcol : ∀ l, (fun y => directImageIdempotent Y N j r y l) ∈ directImageSections N j r := fun l =>
    ⟨fun y => directImageIdempotent_mem N hW j hr y l, mulVec_column_eq_of_mul_eq (directImageIdempotent_mul N hW j hr hr) l⟩
  have hB0 : 0 ≤ ∑ l, polyradiusGaussNorm (fun _ : Fin S.g => r) (w l) * K l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (polyradiusGaussNorm_nonneg _ _) (hK0 l)
  refine ⟨∑ l, polyradiusGaussNorm (fun _ : Fin S.g => r) (w l) * K l, fun k => ?_⟩
  have hsum : (⇑(directImageConnection Y N j))^[k] w =
      ∑ l, (⇑(directImageConnection Y N j))^[k] (w l • fun y => directImageIdempotent Y N j r y l) := by
    conv_lhs => rw [← hw.2, mulVec_eq_sum_smul_columns]
    exact addMonoidHom_iterate_map_sum _ k _ _
  have hB : 0 ≤ (∑ l, polyradiusGaussNorm (fun _ : Fin S.g => r) (w l) * K l) * la ^ k :=
    mul_nonneg hB0 (pow_nonneg hlapos.le k)
  unfold pairVectorNorm
  refine Real.iSup_le (fun x => ?_) hB
  rw [hsum, Finset.sum_apply]
  refine (sum_mem_tateAlgebra_and_gaussNorm_le hr0 _ _
    (fun l _ => (hleibB k (K l) (w l) _ (hK0 l) (hw.1 l) (hcol l) (hKb l)).1 x) hB (fun l _ => ?_)).2
  refine ((hleibB k (K l) (w l) _ (hK0 l) (hw.1 l) (hcol l) (hKb l)).2 x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun l => polyradiusGaussNorm (fun _ : Fin S.g => r) (w l) * K l)
      (fun l _ => mul_nonneg (polyradiusGaussNorm_nonneg _ _) (hK0 l)) (Finset.mem_univ l))
    (pow_nonneg hlapos.le k)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
