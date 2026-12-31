import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.LeadingCoefficient
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.DivisionByP
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem section_family_rescale {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {T : ThetaVarietyData K Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {a a₁ : T.M} {D : C.Dv}
    {e : T.M → C.F} {c c' : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c) (s : T.M → Ω) (hs : ∀ b, s b ≠ 0)
    (hrel : ∀ (V : C.CurvePlace₂) (y b : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 →
      s b * ((c V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))) = (c' V y : Ω) * (T.ϑ (y + a₁ + b) / T.ϑ (y + b))) :
    Kvc C T π a₁ D (fun b => s b • e b) c' := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  intro V y b τ hV hτ hθ
  obtain ⟨hv, hcf⟩ := hK V y b τ hV hτ hθ
  have ht : B.IsUnif V τ := hτ ▸ isUnif_chosenUniformizer C hC.1 V
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [Algebra.smul_def, map_mul, Cv.curve_valuation_algebraMap_eq_one V (hs b), one_mul]
    exact hv
  · dsimp only
    have h0 : C.cf V τ (D V) 0 = 0 := by
      have := Cv.laurentCoeff_add hc ht 0 0 (D V)
      simp only [add_zero] at this
      linear_combination -this
    have hl := (hc V τ ht).2.1 (D V) (s b) (e b) 0
    rw [add_zero, h0, add_zero] at hl
    rw [hl, hcf]
    exact hrel V y b hV hθ

theorem mem_of_sq_mem_closed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
    (hL : IsAlgClosedFiniteTrdeg L) {x : Ω} (hx : x ^ 2 ∈ L) : x ∈ L := by
  have : IsAlgClosed L := hL.1
  have hi2 : IsIntegral L (x ^ 2) := by
    have : x ^ 2 = algebraMap L Ω ⟨x ^ 2, hx⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  have hi : IsIntegral L x := IsIntegral.of_pow (by norm_num) hi2
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one L _
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hi))
  rw [← hz]; exact z.2

theorem fx_mono_field {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L L' : IntermediateField K Ω} (hle : L ≤ L') {X : T.M} (hX : T.IsFixedOverSubfield L X) : T.IsFixedOverSubfield L' X :=
  fun σ hσ => hX σ fun c hc => hσ c (hle hc)

theorem fx_neg_point {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) : T.IsFixedOverSubfield L (-X) :=
  fun σ hσ => by rw [smul_neg, hX σ hσ]

theorem chiv_apply_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (l : T.Λ) :
    T.χv l 0 = 1 := by
  unfold ThetaVarietyData.χv
  rw [map_zero, toMul_zero, Units.val_one]

theorem automorphyFactor_mem_of_fx {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (l : T.Λ)
    (hl : T.IsFixedOverSubfield L (l : T.M)) (W : T.M) (hW : T.IsFixedOverSubfield L W) : (T.c l : Ω) * T.χv l W ∈ L := by
  have hkL := baseField_le_of_closed hU hL
  have h1 : ∀ X, T.IsFixedOverSubfield L X → T.ϑ X ≠ 0 → (T.c l : Ω) * T.χv l X ∈ L := by
    intro X hX hne
    have hq : (T.c l : Ω) * T.χv l X = T.ϑ (X + l) / T.ϑ X := by
      rw [hT.o1 X l]; field_simp
    rw [hq]
    exact L.div_mem (hT.o6a L hL _ (PointFieldValueMembership.fixedBy_add₃ L hX hl)).1 (hT.o6a L hL X hX).1
  obtain ⟨A, hA, hAne⟩ := hT.o11 {0, W} {1} (by
    intro n hn; rw [Finset.mem_singleton] at hn; subst hn
    exact fun hd => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd))
  have hA0 : T.ϑ A ≠ 0 := by simpa using hAne 0 (by simp) 1 (by simp)
  have hWA : T.ϑ (W + A) ≠ 0 := by simpa using hAne W (by simp) 1 (by simp)
  have hAL : T.IsFixedOverSubfield L A := fx_mono_field hkL hA
  obtain ⟨ε, hε⟩ := hT.o3
  have hmA : T.ϑ (-A) ≠ 0 := by
    rw [hε]
    refine mul_ne_zero ?_ hA0
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have sA := h1 A hAL hA0
  have smA := h1 (-A) (fx_neg_point hAL) hmA
  have sWA := h1 (W + A) (PointFieldValueMembership.fixedBy_add₃ L hW hAL) hWA
  have hc0 : (T.c l : Ω) ≠ 0 := (T.c l).ne_zero
  have hcsq : (T.c l : Ω) ^ 2 ∈ L := by
    have : (T.c l : Ω) ^ 2 = ((T.c l : Ω) * T.χv l A) * ((T.c l : Ω) * T.χv l (-A)) := by
      have := automorphyCharacter_map_add T l A (-A)
      rw [add_neg_cancel, chiv_apply_zero] at this
      linear_combination (T.c l : Ω) ^ 2 * this
    rw [this]; exact L.mul_mem sA smA
  have hcL : (T.c l : Ω) ∈ L := mem_of_sq_mem_closed hL hcsq
  have : (T.c l : Ω) * T.χv l W = ((T.c l : Ω) * T.χv l (W + A)) * ((T.c l : Ω) * T.χv l (-A)) / (T.c l : Ω) := by
    have h2 := automorphyCharacter_map_add T l (W + A) (-A)
    rw [add_neg_cancel_right] at h2
    rw [h2]; field_simp
  rw [this]
  exact L.div_mem (L.mul_mem sWA smA) hcL

end PadicSections.G.Mv
