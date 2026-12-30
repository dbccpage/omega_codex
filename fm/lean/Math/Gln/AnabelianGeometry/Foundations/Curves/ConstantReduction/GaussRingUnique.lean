import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueMap

noncomputable section

namespace PadicSections
namespace G

variable {Om F L : Type} [Field Om] [Field F] [Field L] [Algebra Om F] [Algebra L F]
  {O : ValuationSubring Om} [Algebra (IsLocalRing.ResidueField O) L]
  {M : Subring F} {red : M →+* L}

theorem eq_gaussValuationSubring (hO : ConstantsReduceByResidue O M red) (hP : IsConstantTimesUnitQuotient M red Om)
    (V : ValuationSubring F)
    (hd : ∀ m : M, V.valuation ((m : F) - algebraMap L F (red m)) < 1)
    (hL1 : ∀ a : L, a ≠ 0 → V.valuation (algebraMap L F a) = 1)
    (hmax : ∀ o : O, IsLocalRing.residue O o = 0 → V.valuation (algebraMap Om F (o : Om)) < 1) :
    V = GaussValuationSubringOfReduction hO hP := by
  have hLle : ∀ a : L, V.valuation (algebraMap L F a) ≤ 1 := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · exact (hL1 a ha).le
  have hunit : ∀ n : M, red n ≠ 0 → V.valuation (n : F) = 1 := by
    intro n hn
    have : (n : F) = ((n : F) - algebraMap L F (red n)) + algebraMap L F (red n) := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hL1 _ hn]; exact hd n), hL1 _ hn]
  have hMle : ∀ m : M, V.valuation (m : F) ≤ 1 := by
    intro m
    have : (m : F) = ((m : F) - algebraMap L F (red m)) + algebraMap L F (red m) := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le (hd m).le (hLle _))
  have hAV : ∀ f ∈ GaussValuationSubringOfReduction hO hP, f ∈ V := by
    rintro f ⟨x, n, hn, he⟩
    rw [← V.valuation_le_one_iff]
    have h1 := congr_arg V.valuation he
    rw [map_mul, hunit n hn, mul_one] at h1
    rw [h1]; exact hMle x
  ext y
  constructor
  · intro hy
    by_contra hyA
    have hy0 : y ≠ 0 := fun h => hyA (h ▸ (GaussValuationSubringOfReduction hO hP).zero_mem)
    have hyi : y⁻¹ ∈ GaussValuationSubringOfReduction hO hP :=
      ((GaussValuationSubringOfReduction hO hP).mem_or_inv_mem y).resolve_left hyA
    obtain ⟨c, hc⟩ := exists_gauss_valuation_eq_algebraMap hO hP y⁻¹
    obtain ⟨u, hu⟩ := ((GaussValuationSubringOfReduction hO hP).valuation_eq_iff _ _).1 hc
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero, mul_zero] at hu; exact inv_ne_zero hy0 hu.symm
    have hinvu : (((u⁻¹ : (GaussValuationSubringOfReduction hO hP)ˣ) : GaussValuationSubringOfReduction hO hP) : F) *
        (((u : (GaussValuationSubringOfReduction hO hP)ˣ) : GaussValuationSubringOfReduction hO hP) : F) = 1 := by
      have := congr_arg (fun z : GaussValuationSubringOfReduction hO hP => (z : F)) (Units.inv_mul u)
      exact_mod_cast this
    have hinvF : (((u⁻¹ : (GaussValuationSubringOfReduction hO hP)ˣ) : GaussValuationSubringOfReduction hO hP) : F) =
        ((((u : (GaussValuationSubringOfReduction hO hP)ˣ) : GaussValuationSubringOfReduction hO hP) : F))⁻¹ :=
      eq_inv_of_mul_eq_one_left hinvu
    have hcA : algebraMap Om F c ∈ GaussValuationSubringOfReduction hO hP := by
      have : algebraMap Om F c = ((u⁻¹ : (GaussValuationSubringOfReduction hO hP)ˣ) : F) * y⁻¹ := by
        rw [← hu, ← mul_assoc, hinvu, one_mul]
      rw [this]; exact (GaussValuationSubringOfReduction hO hP).mul_mem _ _ (u⁻¹ : (GaussValuationSubringOfReduction hO hP)ˣ).1.2 hyi
    have hcO : c ∈ O := (algebraMap_mem_gaussValuationSubring_iff hO hP c).1 hcA
    have hres : IsLocalRing.residue O ⟨c, hcO⟩ = 0 := by
      by_contra hne
      have hcu : IsUnit (⟨c, hcO⟩ : O) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hne
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hcu
      have hwc : (w : Om) = c⁻¹ := by
        have : c * (w : Om) = 1 := congr_arg Subtype.val hw
        field_simp; linear_combination this
      have hci : algebraMap Om F c⁻¹ ∈ GaussValuationSubringOfReduction hO hP :=
        (algebraMap_mem_gaussValuationSubring_iff hO hP _).2 (hwc ▸ w.2)
      apply hyA
      have : y = ((u⁻¹ : (GaussValuationSubringOfReduction hO hP)ˣ) : F) * algebraMap Om F c⁻¹ := by
        rw [map_inv₀]
        have hy' : y = (((u : (GaussValuationSubringOfReduction hO hP)ˣ) : F) * algebraMap Om F c)⁻¹ := by
          rw [hu, inv_inv]
        rw [hy', mul_inv, hinvF]
      rw [this]; exact (GaussValuationSubringOfReduction hO hP).mul_mem _ _ (u⁻¹ : (GaussValuationSubringOfReduction hO hP)ˣ).1.2 hci
    have hvc := hmax ⟨c, hcO⟩ hres
    have hvu : V.valuation ((u : (GaussValuationSubringOfReduction hO hP)ˣ) : F) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hAV _ (u : (GaussValuationSubringOfReduction hO hP)ˣ).1.2)
    have hvy : V.valuation y ≤ 1 := (V.valuation_le_one_iff _).2 hy
    have h1 : V.valuation (y * y⁻¹) < 1 := by
      rw [map_mul, ← hu, map_mul]
      calc V.valuation y * (V.valuation _ * V.valuation (algebraMap Om F c))
          ≤ 1 * (1 * V.valuation (algebraMap Om F c)) := by gcongr
        _ < 1 := by simpa using hvc
    rw [mul_inv_cancel₀ hy0, map_one] at h1
    exact lt_irrefl _ h1
  · exact hAV y

end G
end PadicSections
