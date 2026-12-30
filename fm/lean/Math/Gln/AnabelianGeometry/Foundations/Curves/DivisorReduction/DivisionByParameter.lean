import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.RationalBases

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem isUnitDenominatorQuotient_mul_inv_parameter (H : IsReductionSetting k p C s u rd rp) {P x : C.CurvePlace₂} (hxP : x ≠ P)
    (hyP : rp x ≠ P) (hEB : HasRationalBasesOfPoleSpaces k C P) {M : ℕ}
    (τ : u) (hτ0 : rd τ ≠ 0) {Dτ : C.Dv} (hD : B.IsDivOf Ω C.F (τ : C.F) Dτ)
    (hA : ∀ V, V ≠ P → 0 ≤ Dτ V) (hx1 : 1 ≤ Dτ x) (hP0 : Dτ P < 0)
    (b : u) (hbU : (b : C.F) ∈ B.LSp ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ x P))
    (hby : rd b ∈ (rp x).1) (hbv : C.vl (rp x) (rd b) ≠ 0)
    {c : C.F} (hc : IsUnitDenominatorQuotient rd P (rp x) c) (hcx : c ∈ x.1) (hcv : C.vl x c = 0) :
    IsUnitDenominatorQuotient rd P (rp x) (c * (τ : C.F)⁻¹) := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  obtain ⟨N, a1, b1, ha1, hb1, hb1y, hb1v, rfl⟩ := hc
  obtain ⟨n, e, he, hei, hsp⟩ := hEB N
  have hDy : ((N : ℤ) • Finsupp.single P 1 : C.Dv) (rp x) = 0 := by
    simp [Finsupp.single_apply, Ne.symm hyP]
  have hex : ∀ i, e i ∈ (rp x).1 := fun i =>
    C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hDy (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨-, ha1x⟩ := reduction_mem_span_and_value_specialises H e he hei (hsp ▸ ha1) a1.2
  obtain ⟨-, hb1x⟩ := reduction_mem_span_and_value_specialises H e he hei (hsp ▸ hb1) b1.2
  obtain ⟨ha1x', -, -⟩ := ha1x x hex
  obtain ⟨hb1x', hwb, hρb⟩ := hb1x x hex
  have hb0x : C.vl x b1 ≠ 0 := by
    intro h0
    apply hb1v
    rw [← hρb]
    have : (⟨C.vl x b1, hwb⟩ : s.w) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hrb10 : rd b1 ≠ 0 := by intro h; apply hb1v; rw [h, C.placeValue_zero hF hΩ _]
  have hb1F : (b1 : C.F) ≠ 0 := fun h => hrb10 (by rw [show b1 = 0 from Subtype.ext h, map_zero])
  have hrb0 : rd b ≠ 0 := by intro h; apply hbv; rw [h, C.placeValue_zero hF hΩ _]
  have hbF : (b : C.F) ≠ 0 := fun h => hrb0 (by rw [show b = 0 from Subtype.ext h, map_zero])
  have hτF0 : (τ : C.F) ≠ 0 := fun h => hτ0 (by rw [show τ = 0 from Subtype.ext h, map_zero])
  have ha1v : C.vl x a1 = 0 := by
    have e1 : (a1 : C.F) = (a1 : C.F) * (b1 : C.F)⁻¹ * b1 := by field_simp
    rw [e1, C.placeValue_mul₃ hF hΩ x hcx hb1x', hcv, zero_mul]
  obtain ⟨uτ, huτ⟩ := isUnit_of_reduction_ne_zero_of_isReductionSetting H hτ0
  let a2 : u := a1 * b * ((uτ⁻¹ : uˣ) : u)
  have h5 : ((uτ⁻¹ : uˣ) : u) * τ = 1 := by rw [← huτ]; exact uτ.inv_mul
  have ha2coe : (a2 : C.F) = a1 * b * (τ : C.F)⁻¹ := by
    show (a1 : C.F) * b * (((uτ⁻¹ : uˣ) : u) : C.F) = _
    congr 1
    exact eq_inv_of_mul_eq_one_left (congr_arg Subtype.val h5)
  have hZx : ∀ V, 0 ≤ C.ResidualZeroDivisor Dτ x P V := by
    intro V
    rw [C.residual_zero_divisor_apply Dτ hxP V]
    by_cases h1 : V = x
    · subst h1; simp [hxP]; omega
    · by_cases h2 : V = P
      · subst h2; simp [h1]
      · simp [h1, h2]; exact hA V h2
  have hbM : (b : C.F) ∈ B.LSp ((M : ℤ) • Finsupp.single P 1) :=
    riemannRochSpace_mono_of_isFunField hF (sub_le_self _ hZx) hbU
  refine ⟨N + M, a2, b1 * b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha2coe]
    exact C.mul_mul_inv_mem_riemannRochSpace hF hΩ hxP hD hτF0 hA hx1 hP0 ha1 ha1x' ha1v hbU
  · have := mul_mem_riemannRochSpace_add hb1 hbM
    rwa [← add_smul, ← Nat.cast_add] at this
  · rw [map_mul]; exact mul_mem hb1y hby
  · rw [map_mul, C.placeValue_mul₃ hF hΩ _ hb1y hby]; exact mul_ne_zero hb1v hbv
  · rw [ha2coe]
    show (a1 : C.F) * (b1 : C.F)⁻¹ * (τ : C.F)⁻¹ = a1 * b * (τ : C.F)⁻¹ * ((b1 : C.F) * b)⁻¹
    field_simp

end

end PadicSections.G.ThetaVarieties
