import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.DeterminantSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.UnitOfPlace
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part01

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mem_place_of_mem_riemannRochSpace {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] (hF : B.IsFunField Ω F)
    (V : B.HPlace Ω F) {D : B.HDiv Ω F} {f : F} (hf : f ∈ B.LSp D) (hV : D V = 0) : f ∈ V.1 := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h := (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hf) V t ht
  rw [hV, neg_zero, zpow_zero] at h
  exact (V.1.valuation_le_one_iff f).1 h

theorem one_le_valuation_uniformizer_zpow_neg {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : B.HPlace Ω F) {t : F}
    (ht : B.IsUnif V t) {m : ℤ} (hm : 0 ≤ m) : (1 : _) ≤ V.1.valuation t ^ (-m) := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.mpr (B.Voc_unif_ne_zero V ht)
  have := (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).2 (neg_nonpos.2 hm)
  rwa [zpow_zero] at this

theorem divisor_deg_multiple_infinity {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (N : ℤ) : B.HDiv.deg (C.nInf N) = N := by
  have h := JacobianThetaDegree.deg_single (C := C) hF C.inf N
  have e : C.nInf N = Finsupp.single C.inf N := by
    unfold Cv.nInf; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]; exact h

theorem ell_multiple_infinity {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hC : C.IsCurveModel) (N : ℤ) (hN : 2 * (C.g : ℤ) - 1 ≤ N) : (C.ℓ (C.nInf N) : ℤ) = N + 1 - C.g := by
  have h := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hC.1 hC.2.1 (X := C.nInf N) (by rw [divisor_deg_multiple_infinity C hC.1]; omega)
  rw [divisor_deg_multiple_infinity C hC.1] at h
  exact h

theorem mem_and_placeValue_sum_smul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) {n : ℕ} (c : Fin n → Ω) (f : Fin n → C.F)
    (hf : ∀ a, f a ∈ V.1) :
    (∑ a, c a • f a) ∈ V.1 ∧ C.vl V (∑ a, c a • f a) = ∑ a, c a * C.vl V (f a) := by
  have hm : ∀ a ∈ Finset.univ, c a • f a ∈ V.1 := fun a _ => by
    rw [Algebra.smul_def]; exact mul_mem (V.2.1 (c a)) (hf a)
  obtain ⟨h1, h2⟩ := C.placeValue_sum hF inferInstance V Finset.univ (fun a => c a • f a) hm
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun a _ => ?_)⟩
  rw [Algebra.smul_def, C.placeValue_mul₃ hF inferInstance V (V.2.1 (c a)) (hf a),
    C.placeValue_algebraMap₂ hF inferInstance V]

end PadicSections.G.ThetaVarieties
