import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.UniformizerComparison
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.LocalFactors
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.DiscMembership

noncomputable section

open PadicSections.B PadicSections.V PadicSections.G.FrobeniusTraceConstantExtension PadicSections.G.UnramifiedGaloisCover

namespace PadicSections
namespace G
namespace GenericDiscValue

open ValuationComapComparison

open Classical in
theorem step1 (hD1 : DiscUnitReduction) (hD2 : DiscParameterReduction)
    {k K Om F : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
    [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
    {s : ConstantPreservingAut₃ k K} {Q : ℕ} (hs : IsFrobeniusSemilinearFiniteOrbits Q s) {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F}
    {eta xP : HPlace Om F} {cP : HPlace k K → HPlace Om F}
    (hSet : SetDat k K Om F s Q act eta xP cP)
    {O : ValuationSubring Om} [Algebra (IsLocalRing.ResidueField O) K] {R : GoodReductionWithPlaces Om O F K ∅}
    (hset : IsClosedEquicharRankOneValuedField Om O) (hRD : ConstantReductionData k K Om F O R)
    (hunifF : ∀ P : HPlace Om F, ∃ t : F, IsUnif P t) (hcPinj : Function.Injective cP)
    (hconDiv : ∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
      IsDivOf Om F (algebraMap K F f) (conDiv cP D))
    (hdivK : ∀ f : K, f ≠ 0 → ∃ D : HDiv k K, IsDivOf k K f D)
    (hunifK : ∀ X : HPlace k K, ∃ t : K, IsUnif X t)
    {V : HPlace k K} (hOV : O.comap (algebraMap K Om) = V.1) {t : K} (ht : IsUnif V t)
    (hQ : 2 ≤ Q) (P1 : HPlace k K) (W1 : HPlace (IsLocalRing.ResidueField O) K)
    (hW1 : W1.1 = V.1) {G1 : F} {n : ℕ} {D1 : HDiv Om F} (hG1 : R.Gr.A.valuation G1 = 1)
    (hG1div : IsDivOf Om F G1 (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 + (n : ℤ) • D1))
    (hD1z : ∀ P' : HPlace Om F, R.Gr.RedAt P' W1 → D1 P' = 0) :
    ∃ zA a1 a2 : Om, zA ≠ 0 ∧ a1 ≠ 0 ∧ a2 ≠ 0 ∧ O.valuation zA = 1 ∧
      O.valuation a1 = O.valuation (algebraMap K Om t) ^ (if HPlace.push s V = V then (1 : ℤ) else 0) ∧
      O.valuation a2 = O.valuation (algebraMap K Om t) ^ (if V = P1 then (1 : ℤ) else 0) ∧
      IsValueAtPlace eta G1 (zA * a1 / a2) := by
  have hcPW1 : ∀ Y, R.Gr.RedAt (cP Y) W1 → Y = V := fun Y h =>
    (constantPlace_redAt_iff_eq hSet hRD hOV hW1).1 h
  set x := algebraMap K Om (s.σ.symm t ^ Q) with hx
  set θ := algebraMap K F t - algebraMap Om F x with hθ
  have hvt1 : O.valuation (algebraMap K Om t) < 1 := lt_one_of_comap (algebraMap K Om) hOV ht.1
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hvt0 : O.valuation (algebraMap K Om t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 ht0
  have hsi : HPlace.push s V = V → V.1.valuation (s.σ.symm t) < 1 := by
    intro hsv
    have := (HPlace.push_lt_iff s V t 1).1 (by rw [hsv]; simpa using ht.1)
    simpa using this
  have hxlt : HPlace.push s V = V → O.valuation x < O.valuation (algebraMap K Om t) := by
    intro hsv
    have h1 := hsi hsv
    have h2 : O.valuation (algebraMap K Om (s.σ.symm t)) ≤ O.valuation (algebraMap K Om t) :=
      le_of_comap (algebraMap K Om) hOV ht0 (ht.2 _ h1)
    rw [hx, map_pow, map_pow]
    calc O.valuation (algebraMap K Om (s.σ.symm t)) ^ Q ≤ O.valuation (algebraMap K Om t) ^ Q :=
          pow_le_pow_left₀ zero_le h2 Q
      _ < O.valuation (algebraMap K Om t) :=
          pow_lt_self_of_lt_one₀ (zero_lt_iff.2 hvt0) hvt1 (by omega)
  have hφ1 : HPlace.push s V = V → θ ∈ R.Gr.A ∧ R.Gr.A.valuation θ = 1 ∧ IsUnif xP θ ∧
      ∀ P' : HPlace Om F, R.Gr.RedAt P' W1 → P' ≠ xP → P'.1.valuation θ = 1 := by
    intro hsv
    exact ResidueDiscLocalFactors.theta_fac hD2 hset hRD cP hunifF hcPinj hconDiv hdivK hunifK V ht
      ((hxlt hsv).trans hvt1) W1 hW1 hcPW1 xP ((xP_redAt_iff_push_eq hs hSet hRD hOV hW1).2 hsv)
      (hSet.2.2.2.2.2.1 t)
  obtain ⟨F1A, F1v, F1⟩ := ResidueDiscValues.fac_val R W1 xP (HPlace.push s V = V)
    (fun h => (xP_redAt_iff_push_eq hs hSet hRD hOV hW1).1 h) θ hφ1
  have hφ2 : V = P1 → algebraMap K F t ∈ R.Gr.A ∧ R.Gr.A.valuation (algebraMap K F t) = 1 ∧
      IsUnif (cP P1) (algebraMap K F t) ∧ ∀ P' : HPlace Om F, R.Gr.RedAt P' W1 → P' ≠ cP P1 →
        P'.1.valuation (algebraMap K F t) = 1 := by
    intro hVP
    have hZ : R.Gr.RedAt (cP P1) W1 := (constantPlace_redAt_iff_eq hSet hRD hOV hW1).2 hVP.symm
    have hZ0 : (cP P1).1.valuation (algebraMap K F t - algebraMap Om F 0) < 1 := by
      rw [map_zero, sub_zero]
      exact lt_one_of_comap (algebraMap K F) (hSet.2.2.2.2.2.2 P1) (by rw [← hVP]; exact ht.1)
    have := ResidueDiscLocalFactors.theta_fac hD2 hset hRD cP hunifF hcPinj hconDiv hdivK hunifK V ht
      (c := 0) (by rw [map_zero]; exact zero_lt_one) W1 hW1 hcPW1 (cP P1) hZ hZ0
    simpa using this
  obtain ⟨F2A, F2v, F2⟩ := ResidueDiscValues.fac_val R W1 (cP P1) (V = P1)
    (fun h => ((constantPlace_redAt_iff_eq hSet hRD hOV hW1).1 h).symm) (algebraMap K F t) hφ2
  have galoisSubgroup_le : G1 ∈ R.Gr.A := (R.Gr.A.valuation_le_one_iff _).1 hG1.le
  have hetaW1 := redAt_eta_of_comap_eq hSet hRD hOV hW1
  obtain ⟨zA, hzA0, hzAv, hzA⟩ := ResidueDiscValues.disc_main hD1 hset R hunifF W1 galoisSubgroup_le hG1 xP (cP P1)
    n D1 hG1div hD1z F1A F1v F1 F2A F2v F2 eta hetaW1
  have hval_t : IsValueAtPlace eta (algebraMap K F t) (algebraMap K Om t) := hSet.2.2.2.2.1 t
  have hx1 : HPlace.push s V = V → O.valuation (algebraMap K Om t - x) = O.valuation (algebraMap K Om t) :=
    fun hsv => Valuation.map_sub_eq_of_lt_left _ (hxlt hsv)
  refine ⟨zA, if HPlace.push s V = V then algebraMap K Om t - x else 1,
    if V = P1 then algebraMap K Om t else 1, hzA0, ?_, ?_, hzAv, ?_, ?_, ?_⟩
  · split_ifs with hsv
    · intro h0; rw [h0, map_zero] at hx1; exact hvt0 (hx1 hsv).symm
    · exact one_ne_zero
  · split_ifs
    · exact (map_ne_zero _).2 ht0
    · exact one_ne_zero
  · split_ifs with hsv
    · rw [hx1 hsv, zpow_one]
    · rw [zpow_zero, map_one]
  · split_ifs
    · rw [zpow_one]
    · rw [zpow_zero, map_one]
  · have hv1 : IsValueAtPlace eta (if HPlace.push s V = V then θ else 1)
        (if HPlace.push s V = V then algebraMap K Om t - x else 1) := by
      refine isVal_ite_one _ fun _ => ?_
      unfold IsValueAtPlace at hval_t ⊢
      have e : θ - algebraMap Om F (algebraMap K Om t - x) =
          algebraMap K F t - algebraMap Om F (algebraMap K Om t) := by
        rw [hθ, map_sub]; ring
      rw [e]; exact hval_t
    have hv2 : IsValueAtPlace eta (if V = P1 then algebraMap K F t else 1)
        (if V = P1 then algebraMap K Om t else 1) := isVal_ite_one _ fun _ => hval_t
    have ha1 : (if HPlace.push s V = V then algebraMap K Om t - x else 1) ≠ 0 := by
      split_ifs with hsv
      · intro h0; rw [h0, map_zero] at hx1; exact hvt0 (hx1 hsv).symm
      · exact one_ne_zero
    have ha2 : (if V = P1 then algebraMap K Om t else 1) ≠ 0 := by
      split_ifs
      · exact (map_ne_zero _).2 ht0
      · exact one_ne_zero
    have hφ1ne : (if HPlace.push s V = V then θ else 1) ≠ 0 := by
      intro h0; rw [h0, map_zero] at F1v; exact zero_ne_one F1v
    have hφ2ne : (if V = P1 then algebraMap K F t else 1) ≠ 0 := by
      intro h0; rw [h0, map_zero] at F2v; exact zero_ne_one F2v
    have h3 := isValue_div (isval_mul hzA hv1 ha1) hv2 ha2
    have e : G1 * (if HPlace.push s V = V then θ else 1)⁻¹ * (if V = P1 then algebraMap K F t else 1) *
        (if HPlace.push s V = V then θ else 1) / (if V = P1 then algebraMap K F t else 1) = G1 := by
      field_simp
    rw [e] at h3
    exact h3

end GenericDiscValue
end G
end PadicSections
