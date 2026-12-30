import Gln.AnabelianGeometry.PadicSection.Covers.Canonical
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.ScaledDerivative

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ ProPGrothendieck.MotivicMarkedExtensions.T1 AbsoluteGrothendieck.ClassGroupPTorsion.C Canonical
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL dm)

theorem cartierStep : Forms.CartierStep := by
  intro p hp κ R _ _ _ _ _ hR
  obtain ⟨_, _, _, d, x, hx⟩ := coordinateStep κ R hR
  let C : CurvesPositiveChar.Fn κ := { F := R }
  obtain ⟨g, -, hg⟩ := (canonicalStep p κ C).2.1
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := CurvesPositiveChar.hs_holds p κ C d x hx
  obtain ⟨c, hc, -⟩ := CurvesPositiveChar.operatorOnForms_of_connectionPower CurvesPositiveChar.hs_holds CurvesPositiveChar.scaledDerivative_holds p κ C d x hx g t K hg ht hK
  obtain ⟨e, hD, hreg⟩ : ∃ e : Ω[R⁄κ] ≃ₗ[R] R, (∀ f, e (KaehlerDifferential.D κ R f) = d f) ∧
      ∀ ω, ω ∈ regular κ R ↔ e ω ∈ LL K :=
    ⟨coeff (C := C) p hx, coeff_D (C := C) p hx, mem_regular_iff (C := C) p hx hK⟩
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Ω[R⁄κ] →+ Ω[R⁄κ], ∀ ω, e (𝒞 ω) = c (e ω) :=
    ⟨(e.symm.toAddMonoidHom.comp c).comp e.toAddMonoidHom, fun _ => e.apply_symm_apply _⟩
  refine ⟨𝒞, fun f ω => e.injective ?_, fun f => ?_, fun ω => ?_, fun ω hω => ?_⟩
  · rw [h𝒞, e.map_smul, e.map_smul, h𝒞]
    exact (hc _).2.1 f
  · obtain rfl | hf := eq_or_ne f 0
    · simp
    have hlog : f ^ (p - 1) * d f = f ^ p * (d f / f) := by
      rw [← pow_sub_one_mul hp.out.ne_zero f, mul_assoc, mul_div_cancel₀ _ hf]
    rw [← e.injective.eq_iff, h𝒞, map_smul, hD, smul_eq_mul, hlog, (hc _).2.1,
      (hc _).2.2.2.1.2 ⟨f, rfl⟩, mul_div_cancel₀ _ hf]
  · simp only [← e.injective.eq_iff, h𝒞, hD, map_zero]
    exact (hc _).2.2.1
  · rw [hreg, h𝒞]
    simpa using (hc (e ω)).2.2.2.2 0 (by simpa using (hreg ω).1 hω)

theorem zerosStep : Forms.ZerosStep := by
  intro p _ κ R _ _ _ _ _ g P hR hgenus hP t ht a ha hreg
  obtain ⟨_, _, _, d, x, hx⟩ := coordinateStep κ R hR
  let C : CurvesPositiveChar.Fn κ := { F := R }
  obtain ⟨-, ⟨g', hg', hg⟩, hforms⟩ := canonicalStep p κ C
  obtain rfl : g = g' := Nat.cast_injective (hgenus.symm.trans hg')
  obtain ⟨⟨τ, hτ⟩, ⟨K, hK⟩, -⟩ := CurvesPositiveChar.hs_holds p κ C d x hx
  obtain ⟨-, hD, hLL⟩ := hforms d x hx
  obtain rfl | ht0 := eq_or_ne t 0
  · simp
  rw [hD t, smul_smul] at hreg ⊢
  rw [hLL K hK, mul_assoc] at hreg
  refine smul_eq_zero_of_left (by_contra fun h0 => ?_) _
  let V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ C.F := ⟨P, hP.mem, hP.ne⟩
  let E : Dv κ C.F := .single V (2 * g - 1 : ℕ)
  have hne := mul_ne_zero (pow_ne_zero (2 * g - 1) ht0) h0
  have hpos : 0 < dm κ (LL (K - E)) := by
    refine (riemannRochDim_pos_iff _).2 ⟨_, hne, fun W => ?_⟩
    obtain rfl | hW := eq_or_ne W V
    · have h₁ := ((val_lt_one_iff V t).1 ht).resolve_left ht0
      have h₂ := (CurvesPositiveChar.rk_mul_ge V (.inr ((mem_iff_ord V a).1 ha))
        (CurvesPositiveChar.rk_reg hK V (P.nonunits_subset ht)) le_rfl).resolve_left h0
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, ord_mul V (pow_ne_zero _ ht0) h0, ord_pow]
      linarith [le_mul_of_one_le_right (Int.natCast_nonneg (2 * g - 1)) h₁]
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hW, sub_zero]
      exact Or.resolve_left hreg hne W
  have h₁ := CurvesPositiveChar.rk_holds p κ C d x hx g τ K hg hτ hK E
  have h₂ := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := E) (by rw [deg_single]; omega)
  omega

end MainClauses.AnabelianReciprocity.PadicSection.Covers
