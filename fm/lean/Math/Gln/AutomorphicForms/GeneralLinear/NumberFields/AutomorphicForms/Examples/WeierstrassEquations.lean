import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.WeierstrassCubic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.HasseZetaFunction

open MvPolynomial WeierstrassCurve NumberField

namespace GeneralLinearForms.Examples₂
namespace Curve

section
variable {R F : Type} [CommRing R] [Field F] [Finite F] (W : WeierstrassCurve R) (ψ : R →+* F) (h : ψ W.Δ ≠ 0) {Q : ℕ} (c : Nat.card F = Q)
include h c

theorem norms (j : ℕ) : ∀ a ∈ weil (weierstrassFrobeniusTrace (W.map ψ)) Q j, ‖a‖ ^ 2 = (Q : ℝ) ^ j := by
  have : (W.map ψ).IsElliptic := ⟨by rw [map_Δ]; exact h.isUnit⟩
  subst c
  rcases j with _ | _ | _ | j
  · simp [weil]
  · simpa [weil] using (s_zeta F F (W.map ψ) (RingHom.id F) 1 (pow_one _).symm).1
  · simp [weil]
  · simp [weil]

theorem counts {E : Type} [Field E] [Finite E] (g : F →+* E) (m : ℕ) (e : Nat.card E = Q ^ m) :
    ((Link.solutions (cubic W) (g.comp ψ)).ncard : ℂ) = ∑ j ∈ .range (2 * 1 + 1), (-1) ^ j * ((weil (weierstrassFrobeniusTrace (W.map ψ)) Q j).map (· ^ m)).sum := by
  have : (W.map ψ).IsElliptic := ⟨by rw [map_Δ]; exact h.isUnit⟩
  subst c
  have a := congrArg (Int.cast : ℤ → ℂ) ((s_cubic R E W (g.comp ψ)).2 inferInstance)
  rw [e, ← W.map_map] at a
  push_cast at a
  rw [a, (s_zeta F E (W.map ψ) g m e).2]
  simp [Finset.sum_range_succ, weil]
  ring
end

theorem not_dvd (V : WeierstrassCurve ℚ) (j : Fin 3) : ¬X j ∣ V.toProjective.polynomial := by
  rintro ⟨g, e⟩
  have h (x : Fin 3 → ℚ) (z : x j = 0) : V.toProjective.Equation x := by rw [Projective.Equation, e, map_mul, eval_X, z, zero_mul]
  simp only [Projective.equation_iff] at h
  fin_cases j
  · have a := h ![0, 1, 1] rfl
    have b := h ![0, -1, 1] rfl
    have c := h ![0, 0, 1] rfl
    simp at a b c
    linarith
  · simpa using h ![1, 0, 0] rfl
  · simpa using h ![1, 0, 0] rfl

theorem regular (V : WeierstrassCurve ℚ) (j : Fin 3) (f : MvPolynomial (Fin 3) ℚ) (h : X j * f ∈ Ideal.span (cubic V)) : f ∈ Ideal.span (cubic V) := by
  rw [cubic, Ideal.mem_span_singleton] at h ⊢
  obtain ⟨g, e⟩ := h
  obtain ⟨g, rfl⟩ := ((X_prime (R := ℚ) (i := j)).dvd_or_dvd ⟨f, e.symm⟩).resolve_left (not_dvd V j)
  exact ⟨g, mul_left_cancel₀ (X_ne_zero j) (e.trans (mul_left_comm ..))⟩

end Curve
open Curve

theorem s_curves : St_curves where
  places K _ _ W h := by
    refine ⟨(s_cubic _ K W _).1 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 h), fun v hv => ?_⟩
    have := v.isMaximal
    let := Ideal.Quotient.field v.asIdeal
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    have d : Ideal.Quotient.mk v.asIdeal W.Δ ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 hv
    have c : Nat.card (𝓞 K ⧸ v.asIdeal) = nm v := by rw [nm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    refine ⟨norms W _ d c, fun E _ _ φ m k e => ?_⟩
    exact counts W _ d c (Ideal.Quotient.lift _ φ fun a ha => (k.ge ha :)) m e
  primes W h := by
    refine ⟨⟨⟨1, 1, cubic W, Set.finite_singleton _, (s_cubic _ ℚ W _).1 (by simpa using h), ?_⟩, rfl, rfl, HEq.rfl⟩, fun p hp pp => ?_⟩
    · rw [Cubic.image]; exact regular _
    have := Fact.mk pp
    have d : Int.castRingHom (ZMod p) W.Δ ≠ 0 := fun z => by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 h) (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z))
      omega
    refine ⟨norms W _ d (Nat.card_zmod p), fun E _ _ m e => ?_⟩
    have := Fintype.ofFinite E
    have := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans e)
    rw [← counts W _ d (Nat.card_zmod p) (ZMod.castHom dvd_rfl E) m e, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ E)]
    rfl
  first := by
    refine ⟨by decide, ?_⟩
    have : Nat.card {P : ZMod 5 × ZMod 5 // P.2 ^ 2 + 0 * P.1 * P.2 + 0 * P.2 = P.1 ^ 3 + 0 * P.1 ^ 2 + 1 * P.1 + 1} = 8 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
    simp only [weierstrassFrobeniusTrace, Affine.equation_iff, this, Nat.card_zmod]
    rfl

end GeneralLinearForms.Examples₂
