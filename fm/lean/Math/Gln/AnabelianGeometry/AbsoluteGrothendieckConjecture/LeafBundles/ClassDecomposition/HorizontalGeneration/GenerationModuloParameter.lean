import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.TaylorProjector

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem sum_smul_mem_subbundleSections (N : leafBundle S L Y) {r : ℝ}
    {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)} {k : ℕ}
    (f : Fin k → MvPowerSeries (Fin S.g) Cp) (v : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hf : ∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) (hv : ∀ j, v j ∈ subbundleSections N E r) :
    ∑ j, f j • v j ∈ subbundleSections N E r := by
  refine ⟨sec_sum_mem _ _ fun j _ => sec_smul_mem (hf j) (hv j).1, ?_⟩
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, (hv j).2]

theorem horizontal_generate_subbundleSections_mod_parameter (N : leafBundle S L Y)
    (Ex : ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (y : Cp)
    (h1 : ∀ r ∈ admissibleNormRadii Cp p,
      (∀ i j, Ex r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ Ex r * Ex r = Ex r ∧
      N.B.e r * Ex r = Ex r ∧ Ex r * N.B.e r = Ex r ∧
      (∀ w ∈ subbundleSections N (Ex r) r, N.B.na w ∈ subbundleSections N (Ex r) r))
    (h3 : ∀ t : ℝ, 0 < t → ∀ r ∈ admissibleNormRadii Cp p, imageGeneratedBy N (Ex r) r (sectionGrowthLe N r y t))
    {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p) :
    ∃ k : ℕ, ∃ hs : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
      (∀ j, hs j ∈ subbundleSections N (Ex r) r ∧
        N.B.na (hs j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • hs j) ∧
      ∀ w ∈ subbundleSections N (Ex r) r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
        ∃ m ∈ subbundleSections N (Ex r) r, (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧
          w = ∑ j, f j • hs j + Y.sF • m := by
  obtain ⟨hE, -, heE, -, hst⟩ := h1 r hrad
  obtain ⟨k, ws, hws, hgen⟩ := h3 (taylorGrowthThreshold Y r) (taylorGrowthThreshold_pos r) r hrad
  have hT := fun j => exists_taylorProjector_subbundleSections N hrad (Ex r) hE heE hst y (hws j).1 (hws j).2
  choose hh hhM hheig mm hmM hvj using hT
  refine ⟨k, hh, fun j => ⟨hhM j, hheig j⟩, fun w hw => ?_⟩
  obtain ⟨f, hf, hwf⟩ := hgen w hw
  refine ⟨f, ∑ j, f j • mm j, sum_smul_mem_subbundleSections N f mm hf hmM, hf, ?_⟩
  rw [hwf, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hvj j, smul_add, smul_comm (f j) Y.sF]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
