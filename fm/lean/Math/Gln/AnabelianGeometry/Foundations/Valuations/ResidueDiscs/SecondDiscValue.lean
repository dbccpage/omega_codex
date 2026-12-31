import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.UniformizerComparison
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.LocalFactors
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.DiscMembership

noncomputable section

open PadicSections.B PadicSections.V PadicSections.G.FrobeniusTraceConstantExtension PadicSections.G.UnramifiedGaloisCover

namespace PadicSections
namespace G
namespace BasePointDiscValue

open ValuationComapComparison

open Classical in
theorem step2 (hD1 : DiscUnitReduction) (hD2 : DiscParameterReduction)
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
    (hQ : 1 ≤ Q) (P0 P1 : HPlace k K) (hP01 : P0 ≠ P1) (W2 : HPlace (IsLocalRing.ResidueField O) K)
    (hW2 : W2.1 = P0.1) {G2 : F} {n : ℕ} {D2 : HDiv Om F} (hG2 : R.Gr.A.valuation G2 = 1)
    (hG2div : IsDivOf Om F G2 (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 + (n : ℤ) • D2))
    (hD2z : ∀ P' : HPlace Om F, R.Gr.RedAt P' W2 → D2 P' = 0) :
    ∃ zB a3 : Om, zB ≠ 0 ∧ a3 ≠ 0 ∧ O.valuation zB = 1 ∧
      O.valuation a3 = O.valuation (algebraMap K Om t) ^
        ((Q : ℤ) * (if HPlace.push s V = P0 then (1 : ℤ) else 0)) ∧
      IsValueAtPlace (cP P0) G2 (zB * a3) := by
  have hcPW2 : ∀ Y, R.Gr.RedAt (cP Y) W2 → Y = P0 := fun Y h =>
    (constantPlace_redAt_iff_eq hSet hRD hOV hW2).1 h
  obtain ⟨t0, ht0⟩ := hunifK P0
  set x0 := algebraMap K Om (s.σ.symm t0 ^ Q) with hx0
  set θ := algebraMap K F t0 - algebraMap Om F x0 with hθ
  have hsi : HPlace.push s V = P0 → IsUnif V (s.σ.symm t0) := fun hsv =>
    IsUnif.of_push s V (by rw [hsv]; exact ht0)
  have ht00 : t0 ≠ 0 := fun h0 => Voc_unif_ne_zero P0 ht0 (by rw [h0, map_zero])
  have hx0v : HPlace.push s V = P0 →
      O.valuation x0 = O.valuation (algebraMap K Om t) ^ Q := by
    intro hsv
    rw [hx0, map_pow, map_pow, unif_eq_of_comap (algebraMap K Om) hOV (hsi hsv) ht]
  have hvt1 : O.valuation (algebraMap K Om t) < 1 := lt_one_of_comap (algebraMap K Om) hOV ht.1
  have hxlt : HPlace.push s V = P0 → O.valuation x0 < 1 := by
    intro hsv
    rw [hx0v hsv]
    exact pow_lt_one₀ zero_le hvt1 (by omega)
  have hφ3 : HPlace.push s V = P0 → θ ∈ R.Gr.A ∧ R.Gr.A.valuation θ = 1 ∧ IsUnif xP θ ∧
      ∀ P' : HPlace Om F, R.Gr.RedAt P' W2 → P' ≠ xP → P'.1.valuation θ = 1 := by
    intro hsv
    exact ResidueDiscLocalFactors.theta_fac hD2 hset hRD cP hunifF hcPinj hconDiv hdivK hunifK P0 ht0
      (hxlt hsv) W2 hW2 hcPW2 xP ((xP_redAt_iff_push_eq hs hSet hRD hOV hW2).2 hsv)
      (hSet.2.2.2.2.2.1 t0)
  obtain ⟨F3A, F3v, F3⟩ := ResidueDiscValues.fac_val R W2 xP (HPlace.push s V = P0)
    (fun h => (xP_redAt_iff_push_eq hs hSet hRD hOV hW2).1 h) θ hφ3
  obtain ⟨F4A, F4v, F4⟩ := ResidueDiscValues.fac_val R W2 (cP P1) False
    (fun h => hP01 ((constantPlace_redAt_iff_eq hSet hRD hOV hW2).1 h).symm) (1 : F) (fun h => h.elim)
  have hG2A : G2 ∈ R.Gr.A := (R.Gr.A.valuation_le_one_iff _).1 hG2.le
  obtain ⟨zB, hzB0, hzBv, hzB⟩ := ResidueDiscValues.disc_main hD1 hset R hunifF W2 hG2A hG2 xP (cP P1)
    n D2 hG2div hD2z F3A F3v F3 F4A F4v F4 (cP P0) (constantPlace_redAt_self hSet hRD P0 hW2)
  simp only [if_false, mul_one] at hzB
  have hval0 : IsValueAtPlace (cP P0) (algebraMap K F t0) 0 := by
    unfold IsValueAtPlace
    rw [map_zero, sub_zero]
    exact lt_one_of_comap (algebraMap K F) (hSet.2.2.2.2.2.2 P0) ht0.1
  have hx00 : x0 ≠ 0 := by
    rw [hx0]
    exact (map_ne_zero _).2 (pow_ne_zero _ (by simpa using ht00))
  refine ⟨zB, if HPlace.push s V = P0 then -x0 else 1, hzB0, ?_, hzBv, ?_, ?_⟩
  · split_ifs
    · exact neg_ne_zero.2 hx00
    · exact one_ne_zero
  · split_ifs with hsv
    · rw [Valuation.map_neg, hx0v hsv, mul_one, zpow_natCast]
    · rw [mul_zero, zpow_zero, map_one]
  · have hv3 : IsValueAtPlace (cP P0) (if HPlace.push s V = P0 then θ else 1)
        (if HPlace.push s V = P0 then -x0 else 1) := by
      refine isVal_ite_one _ fun _ => ?_
      unfold IsValueAtPlace at hval0 ⊢
      have e : θ - algebraMap Om F (-x0) = algebraMap K F t0 - algebraMap Om F 0 := by
        rw [hθ, map_neg, map_zero]; ring
      rw [e]; exact hval0
    have ha3 : (if HPlace.push s V = P0 then -x0 else 1) ≠ 0 := by
      split_ifs
      · exact neg_ne_zero.2 hx00
      · exact one_ne_zero
    have hφne : (if HPlace.push s V = P0 then θ else 1) ≠ 0 := by
      intro h0; rw [h0, map_zero] at F3v; exact zero_ne_one F3v
    have h3 := isval_mul hzB hv3 ha3
    have e : G2 * (if HPlace.push s V = P0 then θ else 1)⁻¹ *
        (if HPlace.push s V = P0 then θ else 1) = G2 := by
      field_simp
    rw [e] at h3
    exact h3

end BasePointDiscValue
end G
end PadicSections
