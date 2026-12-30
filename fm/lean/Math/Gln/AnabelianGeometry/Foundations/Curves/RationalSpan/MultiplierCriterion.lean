import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem key_mem_riemannRoch_space_of_mul_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (hrr : ∀ X : C.Dv, 2 * (C.g : ℤ) - 1 ≤ X.deg → (Module.finrank Ω (B.LSp X) : ℤ) = X.deg + 1 - C.g)
    (hdeg : ∀ V : C.CurvePlace₂, V.deg = 1) (A E P : C.Dv) (hP : P = A + E) (hA : 2 * (C.g : ℤ) ≤ A.deg)
    (T : Set C.F) (hT : Submodule.span Ω T = B.LSp A) (f : C.F) (hf : ∀ h ∈ T, f * h ∈ B.LSp P) :
    f ∈ B.LSp E := by
  refine PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
  by_contra hfv
  have hvt0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have hs0 : (0 : C.Dv) ≤ Finsupp.single V 1 := Finsupp.single_nonneg.2 zero_le_one
  have hle : B.LSp (A - Finsupp.single V 1) ≤ B.LSp A := Cv.riemannRochSpace_LSp_mono (sub_le_self _ hs0)
  have hdA : (A - Finsupp.single V 1).deg = A.deg - 1 := by
    have := PadicSections.G.RiemannRochSpaceMul.deg_add (A - Finsupp.single V 1) (Finsupp.single V 1)
    rw [sub_add_cancel, PadicSections.G.RiemannRochSpaceMul.deg_single, hdeg V] at this
    push_cast at this; omega
  have hne : B.LSp (A - Finsupp.single V 1) ≠ B.LSp A := by
    intro heq
    have h1 := hrr _ (by omega : 2 * (C.g : ℤ) - 1 ≤ (A - Finsupp.single V 1).deg)
    have h2 := hrr A (by omega)
    rw [heq, h2, hdA] at h1
    omega
  obtain ⟨h0, hh0A, hh0⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have hn : ¬ B.InL (A - Finsupp.single V 1) h0 := fun h => hh0 (PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 h)
  unfold B.InL at hn
  push_neg at hn
  obtain ⟨V', t', ht', hlt⟩ := hn
  have hV' : V' = V := by
    by_contra hV
    have e : (A - Finsupp.single V 1 : C.Dv) V' = A V' := by
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hV, sub_zero]
    rw [e] at hlt
    exact absurd (Cv.curveDivisor_inL_of_mem_riemannRochSpace hh0A V' t' ht') (not_le.2 hlt)
  subst hV'
  have e : (A - Finsupp.single V' 1 : C.Dv) V' = A V' - 1 := by
    rw [Finsupp.sub_apply, Finsupp.single_eq_same]
  rw [e, ← Cv.valuation_eq_of_isUnif_of_isUnif₃ ht ht'] at hlt
  have hh0v := Cv.ge_pred ht h0 (-(A V' - 1)) (not_le.2 hlt)
  have hfv' := Cv.ge_pred ht f (-(E V')) hfv
  have hmem : f * h0 ∈ B.LSp P := by
    have : Submodule.span Ω T ≤ (B.LSp P).comap (LinearMap.mulLeft Ω f) :=
      Submodule.span_le.2 fun h hh => hf h hh
    rw [hT] at this
    exact this hh0A
  have hup := Cv.curveDivisor_inL_of_mem_riemannRochSpace hmem V' t ht
  rw [map_mul] at hup
  have hlow := mul_le_mul' hfv' hh0v
  rw [← zpow_add₀ hvt0] at hlow
  have hPV : P V' = A V' + E V' := by rw [hP, Finsupp.add_apply]
  have e2 : -(E V') - 1 + (-(A V' - 1) - 1) = -(P V') - 1 := by rw [hPV]; ring
  rw [e2] at hlow
  have hstrict := zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 hvt0) ht.1
    (show -(P V') - 1 < -(P V') by omega)
  exact absurd (lt_of_lt_of_le hstrict (le_trans hlow hup)) (lt_irrefl _)

end PadicSections.G.ThetaVarieties
