import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def spectralCoordBound (S : W4Base p Cp G) (F0 F : Subfield Cp) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → Cp) (Cb : ℝ), ∀ n : ℕ,
    S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∃ g : ι → padicRationalSpace p S.h → S.PS, (∀ i, ∀ a ∈ s, g i a ∈ S.PolydiscTateAlgebra F0) ∧
        (∀ a ∈ s, f a = ∑ i, C (e i) * g i a) ∧
        ∀ i, S.snorm (∑ b ∈ s, S.mono b (g i b)) ≤ Cb * S.snorm (∑ b ∈ s, S.mono b (f b))

theorem gauss_sum_C_mul_le (S : W4Base p Cp G) {ι : Type} [Fintype ι] (e : ι → Cp)
    (g : ι → S.PS) (hg : ∀ i, g i ∈ S.PolydiscTateAlgebra ⊤) :
    S.gauss (∑ i, C (e i) * g i) ≤ ∑ i, ‖e i‖ * S.gauss (g i) := by
  classical
  have hrad : ∀ i, 0 < S.rad i := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S
  have hmem : ∀ i, C (e i) * g i ∈ polyradiusTateAlgebra Cp S.g S.rad := fun i =>
    mul_mem (MvPowerSeries.isRestricted_C _ _) (Subring.mem_inf.1 (hg i)).1
  suffices H : ∀ t : Finset ι, (∑ i ∈ t, C (e i) * g i) ∈ polyradiusTateAlgebra Cp S.g S.rad ∧
      S.gauss (∑ i ∈ t, C (e i) * g i) ≤ ∑ i ∈ t, ‖e i‖ * S.gauss (g i) from (H Finset.univ).2
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨zero_mem _, ?_⟩
    simp [W4Base.gauss, MvPowerSeries.gaussNorm_zero]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨add_mem (hmem j) ih.1, ?_⟩
    have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrad (hmem j) ih.1
    have h2 : S.gauss (C (e j) * g j) = ‖e j‖ * S.gauss (g j) := by
      show polyradiusGaussNorm S.rad _ = ‖e j‖ * polyradiusGaussNorm S.rad _
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrad (MvPowerSeries.isRestricted_C _ _)
        (Subring.mem_inf.1 (hg j)).1, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C]
    have hn1 : 0 ≤ ‖e j‖ * S.gauss (g j) :=
      mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _)
    have hn2 : 0 ≤ S.gauss (∑ i ∈ t, C (e i) * g i) := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _
    calc S.gauss (C (e j) * g j + ∑ i ∈ t, C (e i) * g i)
        ≤ max (S.gauss (C (e j) * g j)) (S.gauss (∑ i ∈ t, C (e i) * g i)) := h1
      _ ≤ S.gauss (C (e j) * g j) + S.gauss (∑ i ∈ t, C (e i) * g i) :=
          max_le_add_of_nonneg (h2 ▸ hn1) hn2
      _ ≤ ‖e j‖ * S.gauss (g j) + ∑ i ∈ t, ‖e i‖ * S.gauss (g i) := by rw [h2]; linarith [ih.2]

theorem stepFin_of (S : W4Base p Cp G)
    (H : ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) → S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
      IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → isFinitelySpannedOver F0 F →
      spectralCoordBound S F0 F) :
    componentBoundFiniteExtension S := by
  intro hW hmono apply_eq_root_pow_mul F0 F hF0c hCF0 hta hFc hF'F hF0F hfin K hK
  obtain ⟨ι, hι, e, C0, hC⟩ := H F0 F hF0c hCF0 hta hFc hF'F hF0F hfin
  set K1 := max K 0
  set C1 := max C0 0
  refine ⟨(∑ i, ‖e i‖) * K1 * C1, fun n hT s f hf hd a ha => ?_⟩
  obtain ⟨g, hg, hfg, hsn⟩ := hC n hT s f hf hd
  have hx0 : 0 ≤ S.snorm (∑ b ∈ s, S.mono b (f b)) := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _
  have hgi : ∀ i, S.gauss (g i a) ≤ K1 * (C1 * S.snorm (∑ b ∈ s, S.mono b (f b))) := by
    intro i
    have h1 := hK n hT s (g i) (fun b hb => ⟨(hf b hb).1, hg i b hb⟩) hd a ha
    have hs0 : 0 ≤ S.snorm (∑ b ∈ s, S.mono b (g i b)) := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _
    calc S.gauss (g i a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g i b)) := h1
      _ ≤ K1 * S.snorm (∑ b ∈ s, S.mono b (g i b)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ K1 * (C1 * S.snorm (∑ b ∈ s, S.mono b (f b))) := by
          refine mul_le_mul_of_nonneg_left ((hsn i).trans ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
  have hOP : ∀ i, g i a ∈ S.PolydiscTateAlgebra ⊤ := fun i =>
    Subring.mem_inf.2 ⟨(Subring.mem_inf.1 (hg i a ha)).1, fun _ => Subfield.mem_top _⟩
  rw [hfg a ha]
  calc S.gauss (∑ i, C (e i) * g i a) ≤ ∑ i, ‖e i‖ * S.gauss (g i a) :=
        gauss_sum_C_mul_le S e (fun i => g i a) hOP
    _ ≤ ∑ i, ‖e i‖ * (K1 * (C1 * S.snorm (∑ b ∈ s, S.mono b (f b)))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgi i) (norm_nonneg _)
    _ = (∑ i, ‖e i‖) * K1 * C1 * S.snorm (∑ b ∈ s, S.mono b (f b)) := by
        rw [← Finset.sum_mul]; ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
