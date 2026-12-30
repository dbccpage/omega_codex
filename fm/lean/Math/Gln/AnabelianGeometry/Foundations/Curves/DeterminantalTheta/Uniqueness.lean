import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.SpecialDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorEighthStatement_of (completionFactA : Cnn) : PlaceDivisorEighthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d hd d' hd' D hD
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hd1, hd0, hdR⟩ := placeDivisorSeventhStatement_holds p K k Ω hp hU C hC Φ d hd
  have hdg := Cv.place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  have hdegV : ∀ (Z : C.Dv) (V : C.CurvePlace₂), Z.deg = (C.g : ℤ) → (Z - C.pnt V).deg = (C.g : ℤ) - 1 :=
    fun Z V hZ => by rw [Cv.curveDivisor_deg_sub, hZ, Cv.pnt, Cv.deg_single_one_of_place_deg_one₂ hdg]
  by_cases hℓ : C.ℓ D = 0
  · refine completionFactA p K k Ω hp hU C hC id (fun D => d' D = d' Φ.D₀ * d D) Φ.D₀ Φ.hdeg
      (fun _ _ => rfl) (by rw [Finsupp.mapDomain_id]; exact Φ.hℓ) (by simp only [hd1, mul_one])
      ?_ D hD (by rw [Finsupp.mapDomain_id]; exact hℓ)
    intro Z V V' hZ h1 h2 hP
    rw [Finsupp.mapDomain_id] at h1 h2
    obtain ⟨h, hh⟩ := hdR Z hZ
    obtain ⟨h', hh'⟩ := hd' Z hZ
    have hne : ∀ W : C.CurvePlace₂, C.ℓ (Z - C.pnt W) = 0 → d (Z - C.pnt W) ≠ 0 := fun W hW h0 =>
      (hd0 _ (hdegV Z W hZ)).1 h0 hW
    have hcV : C.cf V (Φ.t V) (Z V) h ≠ 0 := by
      intro h0
      apply hne V h1
      rw [hh.2 V, h0, mul_zero]
    set c := C.cf V (Φ.t V) (Z V) h' / C.cf V (Φ.t V) (Z V) h
    have hlin : ∀ W : C.CurvePlace₂, C.cf W (Φ.t W) (Z W) (h' - c • h) =
        C.cf W (Φ.t W) (Z W) h' - c * C.cf W (Φ.t W) (Z W) h := by
      intro W
      have := (hc W (Φ.t W) (Φ.ht W)).2.1 (Z W) (-c) h h'
      rw [show h' - c • h = (-c) • h + h' by rw [neg_smul]; abel, this]
      ring
    have hu : h' - c • h ∈ B.LSp (Z - C.pnt V) := by
      refine (Cv.mem_sub_point_iff_frame_laurentCoeff_eq_zero hc Φ (Submodule.sub_mem _ hh'.1 (Submodule.smul_mem _ _ hh.1)) V).2 ?_
      rw [hlin]
      simp only [c]
      field_simp
      ring
    have hbot : B.LSp (Z - C.pnt V) = ⊥ := by
      have : FiniteDimensional Ω (B.LSp (Z - C.pnt V)) := (hC.2.1.1 _).1
      exact Submodule.finrank_eq_zero.1 h1
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hu
    have hW : ∀ W : C.CurvePlace₂, d' (Z - C.pnt W) = c * d (Z - C.pnt W) := by
      intro W
      rw [hh'.2 W, hh.2 W, hu]
      have := (hc W (Φ.t W) (Φ.ht W)).2.1 (Z W) c h 0
      rw [add_zero, Cv.laurentCoeff_zero hc (Φ.ht W), add_zero] at this
      rw [this]
      ring
    have hcD : c = d' Φ.D₀ := by
      have h3 := hP
      rw [hW V] at h3
      exact mul_right_cancel₀ (hne V h1) h3
    show d' (Z - C.pnt V') = d' Φ.D₀ * d (Z - C.pnt V')
    rw [hW V', hcD]
  · have h0 : d D = 0 := (hd0 D hD).2 hℓ
    obtain ⟨V, hV⟩ := Cv.exists_riemannRochSpace_add_point_eq_of_special hC hc Φ hD hℓ
    have hZ : (D + C.pnt V).deg = (C.g : ℤ) := by
      rw [Cv.curveDivisor_deg_add, hD, Cv.pnt, Cv.deg_single_one_of_place_deg_one₂ hdg]; ring
    obtain ⟨h', hh'⟩ := hd' (D + C.pnt V) hZ
    have hm : h' ∈ B.LSp (D + C.pnt V - C.pnt V) := by
      rw [add_sub_cancel_right, ← hV]; exact hh'.1
    have hcf := (Cv.mem_sub_point_iff_frame_laurentCoeff_eq_zero hc Φ hh'.1 V).1 hm
    have := hh'.2 V
    rw [hcf, mul_zero, add_sub_cancel_right] at this
    rw [this, h0, mul_zero]

end PadicSections.G.ThetaVarieties
