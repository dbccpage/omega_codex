import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section P
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem exists_mem_range_norm_sub_lt (b : ConstantFieldWithResidueMap l Ω κ) (c : ℂ_[l]) {ε : ℝ} (hε : 0 < ε) : ∃ c' ∈ b.j.range, ‖c - c'‖ < ε := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 UniformSpace.Completion.denseRange_coe c ε hε
  refine ⟨(y : ℂ_[l]), (b.ok.2.2.2 _).2 ?_, by rwa [← dist_eq_norm]⟩
  rw [PadicComplex.coe_eq]
  exact (Algebra.IsAlgebraic.isAlgebraic y).algebraMap

theorem exists_closed_intermediateField_le_fieldRange (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (A : Finset ℂ_[l]) (hA : ∀ a ∈ A, a ∈ b.j.range) :
    ∃ L : IntermediateField ℚ_[l] ℂ_[l], IsClosed (L : Set ℂ_[l]) ∧ k.1 ≤ L ∧ (∀ a ∈ A, a ∈ L) ∧
      ∀ s ∈ L, s ∈ b.j.fieldRange := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have hint : ∀ x ∈ (A : Set ℂ_[l]), IsIntegral ℚ_[l] x := fun x hx =>
    ((b.ok.2.2.2 x).1 (hA x hx)).isIntegral
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (A : Set ℂ_[l])) :=
    IntermediateField.finiteDimensional_adjoin hint
  set L : IntermediateField ℚ_[l] ℂ_[l] := k.1 ⊔ IntermediateField.adjoin ℚ_[l] (A : Set ℂ_[l]) with hL
  have hLfd : FiniteDimensional ℚ_[l] L := inferInstance
  refine ⟨L, ?_, le_sup_left, fun a ha => (le_sup_right : IntermediateField.adjoin ℚ_[l] (A : Set ℂ_[l]) ≤ L)
    (IntermediateField.subset_adjoin _ _ ha), ?_⟩
  · have : FiniteDimensional ℚ_[l] L.toSubalgebra.toSubmodule := hLfd
    exact Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule
  · intro s hs
    have h1 : IsAlgebraic ℚ_[l] (⟨s, hs⟩ : L) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ℚ_[l] s := IntermediateField.isAlgebraic_iff.1 h1
    obtain ⟨ω, hω⟩ := (b.ok.2.2.2 s).2 h2
    exact ⟨ω, hω⟩

theorem exists_approx_finite_coeff_mem_range {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (b : ConstantFieldWithResidueMap l Ω κ)
    (C : PolarGapLaurentChart D ℂ_[l] K) (z : K) (hz : C.h z = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : K, C.h z' = z' ∧ ‖z'‖ ≤ ‖z‖ ∧ ‖z - z'‖ ≤ ε ∧
      ∃ A : Finset ℂ_[l], (∀ a ∈ A, a ∈ b.j.range) ∧ ∀ j i, C.co z' j i ∈ A := by
  have hα : ∀ c : ℂ_[l], ∃ c' ∈ b.j.range, ‖c - c'‖ ≤ ε ∧ ‖c'‖ ≤ ‖c‖ ∧ (c = 0 → c' = 0) := by
    intro c
    by_cases h0 : c = 0
    · refine ⟨0, ⟨0, map_zero _⟩, ?_, ?_, fun _ => rfl⟩
      · rw [h0, sub_zero, norm_zero]; exact hε.le
      · rw [norm_zero]; exact norm_nonneg _
    · have hc : 0 < ‖c‖ := norm_pos_iff.2 h0
      obtain ⟨c', hc', hd⟩ := exists_mem_range_norm_sub_lt b c (lt_min hε hc)
      refine ⟨c', hc', hd.le.trans (min_le_left _ _), ?_, fun h => absurd h h0⟩
      have e : c' = c - (c - c') := by ring
      rw [e, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_neg]; exact hd.le.trans (min_le_right _ _)))
  choose α hαr hαε hαn hα0 using hα
  have hcon : ∀ j i, ‖C.co z j i‖ ≤ ‖z‖ := fun j i => (C.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j i
  have hex : ∃ x, C.co x = fun j i => α (C.co z j i) := by
    refine (C.rg _).2 ⟨⟨‖z‖, fun j i => (hαn _).trans (hcon j i)⟩, fun j => ?_⟩
    have ht := ((C.rg (C.co z)).1 ⟨z, rfl⟩).2 j
    have htn : Tendsto (fun i => ‖C.co z j i‖) atBot (nhds 0) := by simpa using ht.norm
    exact squeeze_zero_norm (fun i => hαn _) htn
  obtain ⟨z', hz'⟩ := hex
  obtain ⟨h1, h2⟩ := ((C.ft z).2.2.2).1 hz
  refine ⟨z', ?_, ?_, ?_, ?_⟩
  · refine ((C.ft z').2.2.2).2 ⟨fun j i hi => ?_, fun p hp => ?_⟩
    · rw [hz']; show α (C.co z j i) = 0; rw [h1 j i hi]; exact hα0 0 rfl
    · have e : po (C.co z') p = α (po (C.co z) p) := by rw [hz']; rfl
      rw [e, h2 p hp]; exact hα0 0 rfl
  · exact (C.nr z' ‖z‖ (norm_nonneg _)).2 fun j i => by rw [hz']; exact (hαn _).trans (hcon j i)
  · refine (C.nr _ ε hε.le).2 fun j i => ?_
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hz']
    exact hαε _
  · refine ⟨(insert 0 (D.Γ.image fun p => po (C.co z) p)).image α, fun a ha => ?_, fun j i => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
      exact hαr c
    · rw [hz']
      refine Finset.mem_image_of_mem α ?_
      by_cases h0 : C.co z j i = 0
      · rw [h0]; exact Finset.mem_insert_self _ _
      · have hi : i < 0 := by
          by_contra hge
          exact h0 (h1 j i (not_lt.1 hge))
        have hm : -(((-i - 1).toNat : ℤ) + 1) = i := by
          rw [Int.toNat_of_nonneg (by omega)]; ring
        have hpo : po (C.co z) (j, (-i - 1).toNat) = C.co z j i := by
          unfold po; simp only; rw [hm]
        have hp : (j, (-i - 1).toNat) ∈ D.Γ := by
          by_contra hp
          exact h0 (hpo ▸ h2 _ hp)
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, hp, hpo⟩)

end P
end PadicSections.G.LocalCurveModels
