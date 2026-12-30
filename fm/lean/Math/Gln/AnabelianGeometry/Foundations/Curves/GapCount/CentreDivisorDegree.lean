import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.CentreDivisor
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace PolarDivisorDegree
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem isRegularOffDiscs_of_mem_riemannRochSpace (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q)
    (hu : ∀ V : HPlace Ω F, ∃ t, IsUnif V t) (n : ℕ) {a : F} (ha : InL (CentreDivisorMultiple Q n) a) : IsRegularOffDiscs X a := by
  rw [isRegularOffDiscs_iff]
  intro P hP
  have hoff : ∀ j, Q j 0 ≠ P := fun j h => hP j (h ▸ (ov_and_val_centre X Q hQ j).1)
  obtain ⟨t, ht⟩ := hu P
  have h := ha P t ht
  rw [Dn_off Q n P hoff, neg_zero, zpow_zero] at h
  exact (P.1.valuation_le_one_iff a).1 h

theorem expansion_coeff_eq_zero_of_mem_riemannRochSpace (h0 : L0) (h2 : M2) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q)
    (hu : ∀ V : HPlace Ω F, ∃ t, IsUnif V t) (n : ℕ) {a : F} (ha : InL (CentreDivisorMultiple Q n) a) :
    ∀ j i, i < -(n : ℤ) → X.e a j i = 0 := by
  intro j i hi
  have hreg : ∀ P, M.PlaceReducesTo₂ P (X.w j) → X.ta j ^ n * a ∈ P.1 := by
    intro P hP
    have htaP : X.ta j ∈ P.1 := by
      obtain ⟨c, hc, -⟩ := hP (X.ta j) (by
        rw [LtL_D1_PtA.chart_eq_inv_of_reduction_not_mem ((X.pl.2.2.1 (X.w j)).2 ⟨j, rfl⟩)]; exact ((X.pl.2.2.2 j).2.1))
      exact LtL_D1_PtA.mem_of_val hc
    by_cases haP : a ∈ P.1
    · exact mul_mem (pow_mem htaP n) haP
    · obtain ⟨j', hj'⟩ : ∃ j', Q j' 0 = P := by
        by_contra hne
        push Not at hne
        obtain ⟨t, ht⟩ := hu P
        have h := ha P t ht
        rw [Dn_off Q n P hne, neg_zero, zpow_zero] at h
        exact haP ((P.1.valuation_le_one_iff a).1 h)
      subst hj'
      have hjj : j' = j := disc_eq h2 X (ov_and_val_centre X Q hQ j').1 hP
      subst hjj
      have hU := unif_Q X Q hQ j'
      have hv := ha (Q j' 0) (X.ta j') hU
      rw [Dn_at Q n (Q_inj h2 X Q hQ) j'] at hv
      rw [← (Q j' 0).1.valuation_le_one_iff, map_mul, map_pow]
      have hne := valuation_ne_zero_of_isUnif₄ hU
      calc _ ≤ (Q j' 0).1.valuation (X.ta j') ^ n * (Q j' 0).1.valuation (X.ta j') ^ (-(n : ℤ)) :=
            by gcongr
        _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hne)]
  have hx := (((X.xp.2 (X.ta j ^ n * a)).2.2 j).2.1).1 hreg (i + n) (by omega)
  rw [FinitenessOfGaps.shift h0 X j a n (i + n)] at hx
  simpa using hx

theorem deg_sum {ι : Type} (s : Finset ι) (f : ι → HDiv Ω F) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := by
  refine Finset.induction_on s ?_ ?_
  · simp [HDiv.deg]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divisor_deg_add₄, ih]

theorem deg_Dn (hdeg : ∀ V : HPlace Ω F, V.deg = 1) (Q : Fin (r + 1) → Ω → HPlace Ω F) (n : ℕ) :
    (CentreDivisorMultiple Q n).deg = ((r : ℤ) + 1) * n := by
  unfold CentreDivisorMultiple
  rw [deg_sum]
  simp only [divisor_deg_single₃, hdeg, Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end PolarDivisorDegree
end PadicSections.G.LocalCurveModels
