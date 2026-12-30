import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscGaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromApproximations

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_finite_support_gauss_sub_le (S : W4Base p Cp G) {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ S.PolydiscTateAlgebra F, ∃ N : Finset (Fin S.g →₀ ℕ), (∀ I ∉ N, coeff I g = 0) ∧
      S.gauss (f - g) ≤ ε := by
  classical
  have hf' : f ∈ S.PolydiscTateAlgebra ⊤ := ⟨(Subring.mem_inf.1 hf).1, fun I => Subfield.mem_top _⟩
  have hev : ∀ᶠ t in cofinite, gaussWeightTerm S f t < ε :=
    (gaussWeightTerm_tendsto S hf').eventually (gt_mem_nhds hε)
  have hfin : {t | ¬ gaussWeightTerm S f t < ε}.Finite := Filter.eventually_cofinite.1 hev
  set N := hfin.toFinset with hN
  let g : S.PS := fun I => if I ∈ N then coeff I f else 0
  have hcg : ∀ I, coeff I g = if I ∈ N then coeff I f else 0 := fun I => rfl
  refine ⟨g, ⟨?_, fun I => ?_⟩, N, fun I hI => by rw [hcg, if_neg hI], ?_⟩
  · show Tendsto (fun t : Fin S.g →₀ ℕ => ‖coeff t g‖ * t.prod (S.rad · ^ ·)) cofinite (nhds 0)
    refine tendsto_nhds_of_eventually_eq ?_
    refine Filter.eventually_cofinite.2 ((N : Set (Fin S.g →₀ ℕ)).toFinite.subset ?_)
    intro t ht
    by_contra hm
    apply ht
    simp only [hcg, if_neg (show t ∉ N from hm), norm_zero, zero_mul]
  · rw [hcg]
    split_ifs
    · exact (Subring.mem_inf.1 hf).2 I
    · exact zero_mem F
  · refine w_gauss_le S fun t => ?_
    unfold gaussWeightTerm
    rw [map_sub, hcg]
    split_ifs with h
    · rw [sub_self, norm_zero, zero_mul]; exact hε.le
    · rw [sub_zero]
      have : t ∉ {t | ¬ gaussWeightTerm S f t < ε} := by
        intro h'; exact h (hfin.mem_toFinset.2 h')
      simp only [Set.mem_ofPred_eq, not_not] at this
      exact this.le

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
