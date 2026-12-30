import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem laurentCoeff_eq_of_isExp (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {f : C.F}
    {a : ℤ → Ω} (ha : C.IsExp V t f a) (j : ℤ) : C.cf V t j f = a j := by
  have hex : ∃ a, C.IsExp V t f a := ⟨a, ha⟩
  unfold Cv.cf
  rw [dif_pos hex]
  have := ((hc V t ht).1 f).unique (Classical.choose_spec hex) ha
  rw [this]

theorem exists_valuation_sub_algebraMap_lt_one_of_isUnif (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {f : C.F}
    (hf : f ∈ V.1) : ∃ b : Ω, V.1.valuation (f - algebraMap Ω C.F b) < 1 := by
  obtain ⟨a, ha, -⟩ := (hc V t ht).1 f
  have hv : V.1.valuation f ≤ V.1.valuation t ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff f).2 hf
  have hpos := ((hc V t ht).2.2.1 f 0).1 hv
  have hz : ∀ j, 0 < j → a j = 0 := fun j hj => (laurentCoeff_eq_of_isExp hc ht ha j).symm.trans (hpos j hj)
  obtain ⟨M, hM, hN⟩ := ha
  refine ⟨a 0, ?_⟩
  have h0 := hN 0
  have hs : (∑ i ∈ Finset.Icc (-((0 : ℕ) : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i)) =
      algebraMap Ω C.F (a 0) := by
    by_cases hM0 : 0 ≤ M
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro i hi hi0
        have : 0 < i := by
          simp only [Finset.mem_Icc] at hi
          omega
        rw [hz i this, map_zero, zero_mul]
      · intro h0'
        exact absurd (Finset.mem_Icc.2 ⟨by simp, hM0⟩) h0'
    · rw [Finset.sum_eq_zero, hM 0 (by omega), map_zero]
      intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
  rw [hs] at h0
  simp only [Nat.cast_zero, zero_add, zpow_one] at h0
  exact lt_of_le_of_lt h0 ht.1

theorem place_deg_eq_one_of_hasLaurentCoefficients (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) : V.deg = 1 := by
  have ht := Φ.ht V
  unfold B.HPlace.deg
  set Q := V.ring ⧸ (V.max).comap V.ring.subtype
  have h1 : (1 : C.F) ∈ V.ring := V.1.one_mem
  let q1 : Q := Submodule.Quotient.mk ⟨1, h1⟩
  have hq1 : q1 ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have : V.1.valuation (1 : C.F) < 1 := h
    rw [map_one] at this
    exact lt_irrefl _ this
  rw [finrank_eq_one_iff_of_nonzero' q1 hq1]
  intro w
  induction w using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨b, hb⟩ := exists_valuation_sub_algebraMap_lt_one_of_isUnif hc ht (f := (x : C.F)) x.2
    refine ⟨b, ?_⟩
    change b • Submodule.Quotient.mk _ = _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    change V.1.valuation ((b • (⟨1, h1⟩ : V.ring) - x : V.ring) : C.F) < 1
    rw [← Valuation.map_neg]
    convert hb using 2
    simp [Algebra.smul_def]

end Cv

end PadicSections.G.ThetaVarieties
