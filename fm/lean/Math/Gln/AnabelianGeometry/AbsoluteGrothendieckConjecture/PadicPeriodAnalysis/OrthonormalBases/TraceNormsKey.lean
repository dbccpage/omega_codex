import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Polynomial

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

abbrev subfieldNontriviallyNormedField (Ph0 : Subfield L) (hnt : ∃ x ∈ Ph0, 1 < ‖x‖) : NontriviallyNormedField Ph0 :=
  { (inferInstance : NormedField Ph0) with
    non_trivial := by
      obtain ⟨x, hx, h1⟩ := hnt
      exact ⟨⟨x, hx⟩, h1⟩ }

theorem norm_eq_spectralNorm_of_isAlgebraic (Ph0 : Subfield L) (hc : IsClosed (Ph0 : Set L))
    [CompleteSpace L] (hnt : ∃ x ∈ Ph0, 1 < ‖x‖) (w : L) (hw : IsAlgebraic Ph0 w) :
    ‖w‖ = spectralNorm Ph0 L w := by
  let _ := subfieldNontriviallyNormedField Ph0 hnt
  have : CompleteSpace Ph0 := hc.completeSpace_coe
  set W := IntermediateField.adjoin Ph0 ({w} : Set L) with hW
  have : Algebra.IsAlgebraic Ph0 W := by
    have : FiniteDimensional Ph0 W := IntermediateField.adjoin.finiteDimensional hw.isIntegral
    infer_instance
  let f : AbsoluteValue W ℝ :=
    { toFun := fun z => ‖(z : L)‖
      map_mul' := fun a b => by simp [norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : L) (b : L) }
  have hext : ∀ x : Ph0, f (algebraMap Ph0 W x) = ‖x‖ := fun x => rfl
  have h := spectralNorm_unique_field_norm_ext hext (IntermediateField.AdjoinSimple.gen Ph0 w)
  have e1 : f (IntermediateField.AdjoinSimple.gen Ph0 w) = ‖w‖ := rfl
  rw [e1] at h
  rw [h]
  simp only [spectralNorm]
  rw [IntermediateField.minpoly_eq]
  rfl

theorem norm_eq_of_aeval_minpoly_eq_zero (Ph0 : Subfield L) (hc : IsClosed (Ph0 : Set L)) [CompleteSpace L]
    (hnt : ∃ x ∈ Ph0, 1 < ‖x‖) (w ρ : L) (hw : IsAlgebraic Ph0 w)
    (hρ : aeval ρ (minpoly Ph0 w) = 0) : ‖ρ‖ = ‖w‖ := by
  have hwi : IsIntegral Ph0 w := hw.isIntegral
  have hρa : IsAlgebraic Ph0 ρ := ⟨minpoly Ph0 w, minpoly.ne_zero hwi, hρ⟩
  have hmin : minpoly Ph0 w = minpoly Ph0 ρ :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hwi) hρ (minpoly.monic hwi)
  rw [norm_eq_spectralNorm_of_isAlgebraic Ph0 hc hnt ρ hρa, norm_eq_spectralNorm_of_isAlgebraic Ph0 hc hnt w hw]
  simp only [spectralNorm]
  rw [hmin]

theorem multiset_sum_le (s : Multiset L) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x ∈ s, ‖x‖ ≤ C) :
    ‖s.sum‖ ≤ C := by
  induction s using Multiset.induction_on with
  | empty => simpa using hC
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Multiset.mem_cons_self _ _)) ?_)
    exact ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem norm_algebraMap_trace_le [CompleteSpace L] [IsAlgClosed L] (Ph0 : Subfield L)
    (hc : IsClosed (Ph0 : Set L)) (hnt : ∃ x ∈ Ph0, 1 < ‖x‖)
    (E : IntermediateField Ph0 L) (M : IntermediateField E L) [FiniteDimensional E M]
    (halg : ∀ z : L, z ∈ M → IsAlgebraic Ph0 z) (z : M) :
    ‖algebraMap E L (Algebra.trace E M z)‖ ≤ ‖(z : L)‖ := by
  have hsplit : ((minpoly E z).map (algebraMap E L)).Splits := IsAlgClosed.splits _
  rw [_root_.trace_eq_sum_roots hsplit]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  refine multiset_sum_le _ _ (norm_nonneg _) (fun ρ hρ => ?_)
  have hzalg := halg (z : L) z.2
  have hρE : aeval ρ (minpoly E z) = 0 := by
    rw [mem_aroots'] at hρ; exact hρ.2
  have hdvd : minpoly E (z : L) ∣ (minpoly Ph0 (z : L)).map (algebraMap Ph0 E) :=
    minpoly.dvd_map_of_isScalarTower Ph0 E (z : L)
  rw [IntermediateField.minpoly_eq] at hρE
  have hρP : aeval ρ (minpoly Ph0 (z : L)) = 0 := by
    obtain ⟨c, hcq⟩ := hdvd
    have := congrArg (aeval ρ) hcq
    rw [map_mul, hρE, zero_mul, aeval_map_algebraMap] at this
    exact this
  exact (norm_eq_of_aeval_minpoly_eq_zero Ph0 hc hnt (z : L) ρ hzalg hρP).le

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
