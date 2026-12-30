import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Hypotheses

namespace AbsoluteGrothendieck.SenModuleBundle.Bd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem pos_of_mem_admissibleNormRadii₃ {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) : 0 < r :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1

theorem one_div_le_sqrt_of_mem_admissibleNormRadii {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) : 1 / r ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 := pos_of_mem_admissibleNormRadii₃ hr
  rw [div_le_iff₀ h0]
  calc (1 : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hp]; norm_num
    _ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) * r := mul_le_mul_of_nonneg_left hr.1 (Real.rpow_nonneg hp.le _)

theorem gaussNorm_ds_le {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) :
    Y.ds f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ds f) ≤
        ‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2) * polyradiusGaussNorm (fun _ : Fin S.g => r) f := by
  have h0 := pos_of_mem_admissibleNormRadii₃ hr
  obtain ⟨hm, hb⟩ := tateVectorFieldBound_thm Y.gc Y.gc_int (fun _ => r) (fun _ => ⟨h0, hr.2.1⟩) f hf
  have hC : (C Y.cs : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r := MvPowerSeries.isRestricted_C _ _
  rw [Y.derivationEq]
  refine ⟨Subring.mul_mem _ hC hm, ?_⟩
  rw [tateGaussNormMul_thm (fun _ => r) (fun _ => h0) _ hC _ hm,
    (tateGaussNormBasic_thm (fun _ => r) (fun _ => h0)).2.2.1 Y.cs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb _ (Real.rpow_nonneg (Nat.cast_nonneg p) _) (fun _ => one_div_le_sqrt_of_mem_admissibleNormRadii hr)) (norm_nonneg _)

theorem leafDerivation_bounded {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) :
    AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.leafDerivationBounded Y := fun _ hr =>
  ⟨‖Y.cs‖ * (p : ℝ) ^ ((1 : ℝ) / 2),
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _),
    fun _ hf => gaussNorm_ds_le Y hr hf⟩

end

end AbsoluteGrothendieck.SenModuleBundle.Bd
