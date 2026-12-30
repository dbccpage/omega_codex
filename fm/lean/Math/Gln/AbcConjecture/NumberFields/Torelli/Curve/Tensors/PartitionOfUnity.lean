import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.LocalBumps

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf}

theorem exists_bump {K O : Set S.C} (hK : IsClosed K) (hO : IsOpen O) (h : K ⊆ O) : ∃ χ : S.C → ℝ,
    (∀ P, S.SmoothAt 0 0 (fun Q => χ Q) P) ∧ (∀ P, χ P ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ P in 𝓝ˢ K, χ P = 1) ∧
      tsupport χ ⊆ O := by
  classical
  have hloc : ∀ P ∈ K, ∃ β : S.C → ℝ, (∀ R, S.SmoothAt 0 0 (fun Q => (β Q : ℂ)) R) ∧
      (∀ Q, β Q ∈ Icc (0 : ℝ) 1) ∧ {Q | β Q = 1} ∈ 𝓝 P ∧ tsupport β ⊆ O :=
    fun P hP => basic_local_bump P (hO.mem_nhds (h hP))
  choose! β hβs hβi hβ1 hβt using hloc
  obtain ⟨t, ht⟩ := hK.isCompact.elim_nhds_subcover (fun P => interior {Q | β P Q = 1})
    (fun P hP => interior_mem_nhds.2 (hβ1 P hP))
  set σ : S.C → ℝ := fun Q => ∑ P ∈ t, β P Q
  have hσ0 : ∀ Q, 0 ≤ σ Q := fun Q => Finset.sum_nonneg fun P hP => (hβi P (ht.1 P hP) Q).1
  refine ⟨fun Q => Real.smoothTransition (σ Q), fun R => ?_, fun Q => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · exact smoothAt_ofReal_comp Real.smoothTransition.contDiff
      (smoothAt_ofReal_sum t β fun P hP => hβs P (ht.1 P hP) R)
  · have hU : IsOpen (⋃ P ∈ t, interior {Q | β P Q = 1}) := isOpen_biUnion fun _ _ => isOpen_interior
    filter_upwards [hU.mem_nhdsSet.2 ht.2] with Q hQ
    obtain ⟨P, hP, hQP⟩ := mem_iUnion₂.1 hQ
    apply Real.smoothTransition.one_of_one_le
    have h1 : β P Q = 1 := interior_subset (s := {Q | β P Q = 1}) hQP
    calc (1 : ℝ) = β P Q := h1.symm
      _ ≤ σ Q := Finset.single_le_sum (f := fun P => β P Q) (fun P hP => (hβi P (ht.1 P hP) Q).1) hP
  · have hcl : IsClosed (⋃ P ∈ t, tsupport (β P)) := isClosed_biUnion_finset fun _ _ => isClosed_tsupport _
    refine (closure_minimal ?_ hcl).trans ?_
    · intro Q hQ
      by_contra hne
      apply hQ
      have : ∀ P ∈ t, β P Q = 0 := fun P hP => by
        by_contra h'
        exact hne (mem_iUnion₂.2 ⟨P, hP, subset_tsupport _ h'⟩)
      show Real.smoothTransition (σ Q) = 0
      rw [show σ Q = 0 from Finset.sum_eq_zero this]
      exact Real.smoothTransition.zero
    · exact iUnion₂_subset fun P hP => hβt P (ht.1 P hP)

theorem exists_partition (O : S.C → Set S.C) (h : ∀ P, O P ∈ 𝓝 P) : ∃ (T : Finset S.C) (χ : S.C → S.C → ℝ),
    (∀ R P, S.SmoothAt 0 0 (fun Q => χ R Q) P) ∧ (∀ R P, 0 ≤ χ R P) ∧ (∀ P, ∑ R ∈ T, χ R P = 1) ∧
      ∀ R, tsupport (χ R) ⊆ O R := by
  classical
  choose β hβs hβi hβ1 hβt using fun P => basic_local_bump P (h P)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun P => interior {Q | β P Q = 1})
    (fun P _ => interior_mem_nhds.2 (hβ1 P))
  set σ : S.C → ℝ := fun Q => ∑ P ∈ t, β P Q
  have hσ1 : ∀ Q, 1 ≤ σ Q := by
    intro Q
    obtain ⟨P, hP, hQP⟩ := mem_iUnion₂.1 (ht.2 (mem_univ Q))
    have h1 : β P Q = 1 := interior_subset (s := {Q | β P Q = 1}) hQP
    calc (1 : ℝ) = β P Q := h1.symm
      _ ≤ σ Q := Finset.single_le_sum (f := fun P => β P Q) (fun P _ => (hβi P Q).1) hP
  have hσ0 : ∀ Q, σ Q ≠ 0 := fun Q => (lt_of_lt_of_le one_pos (hσ1 Q)).ne'
  refine ⟨t, fun R Q => if R ∈ t then β R Q * (σ Q)⁻¹ else 0, fun R P => ?_, fun R P => ?_, fun P => ?_,
    fun R => ?_⟩
  · by_cases hR : R ∈ t
    · simp only [hR, ↓reduceIte]
      exact smoothAt_ofReal_mul (hβs R P) (smoothAt_ofReal_inv (smoothAt_ofReal_sum t β fun P' _ => hβs P' P) (hσ0 P))
    · simp only [hR, ↓reduceIte]
      have := SmoothAt.zero (S := S) (p := 0) (q := 0) (P := P)
      simpa using this
  · show 0 ≤ (if R ∈ t then β R P * (σ P)⁻¹ else 0)
    split_ifs
    · exact mul_nonneg (hβi R P).1 (inv_nonneg.2 (le_trans zero_le_one (hσ1 P)))
    · exact le_rfl
  · show ∑ R ∈ t, (if R ∈ t then β R P * (σ P)⁻¹ else 0) = 1
    rw [Finset.sum_congr rfl (g := fun R => β R P * (σ P)⁻¹) fun R hR => by simp only [hR, ↓reduceIte],
      ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hσ0 P)
  · show tsupport (fun Q => if R ∈ t then β R Q * (σ Q)⁻¹ else 0) ⊆ O R
    by_cases hR : R ∈ t
    · refine (closure_mono ?_).trans (hβt R)
      intro Q hQ
      simp only [Function.mem_support, hR, ↓reduceIte] at hQ
      exact fun h' => hQ (by rw [h', zero_mul])
    · have : (fun Q => if R ∈ t then β R Q * (σ Q)⁻¹ else 0) = fun _ => (0 : ℝ) := by
        funext Q; simp [hR]
      rw [this]
      have e : tsupport (fun _ : S.C => (0 : ℝ)) = ∅ := tsupport_zero
      rw [e]; exact empty_subset _

end Surf
end AbcNumberFields.Torelli
