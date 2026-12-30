import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isUnif_sub_value_of_deriv_unit (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) {x : C.F} (hxF : x ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (hdx : P.1.valuation (Δ.dr x) = 1) : B.IsUnif P (x - algebraMap Ω C.F (C.vl P x)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := functionField_charP C p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  obtain ⟨τ, hτ, hdrτ, -⟩ := exists_uniformizer_deriv_unit_at_genericPoint hp hU hDe2 C hC Δ P hP
  obtain ⟨-, hB, -, -⟩ := hDe2 p K k Ω hp hU C hC Δ
  have hreg := PadicSections.G.mem_place_of_genericPoint C _ P hP _ hxF
  set u := x - algebraMap Ω C.F (C.vl P x) with hu
  have hu1 : P.1.valuation u < 1 := PadicSections.G.valuation_sub_value_lt_one_of_uniformizer C hcj hun P hreg
  have hdru : P.1.valuation (Δ.dr u) = 1 := by
    rw [hu, map_sub, Derivation.map_algebraMap, sub_zero]; exact hdx
  refine ⟨hu1, fun a ha => le_trans (hτ.2 a ha) ?_⟩
  by_contra hlt
  push Not at hlt
  have hdisc := exists_valuation_eq_unif_zpow₂ hF hτ
  have hdτ : Δ.dr τ ≠ 0 := derivation_uniformizer_ne_zero₂ Δ hτ
  obtain ⟨a, ha, -⟩ := hB τ hdτ u
  have hder : Δ.dr u = Δ.dr τ * ∑ i : Fin p, ((i : ℕ) : C.F) * a i ^ p * τ ^ ((i : ℕ) - 1) := by
    rw [ha, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    ring
  have hS : P.1.valuation (∑ i : Fin p, ((i : ℕ) : C.F) * a i ^ p * τ ^ ((i : ℕ) - 1)) = 1 := by
    have h := congrArg P.1.valuation hder
    rw [hdru, map_mul, hdrτ, one_mul] at h
    exact h.symm
  have g0 := valuation_unif_pos hτ
  have hsum := (valuation_sum_eq_max_of_distinct P (fun i : Fin p => a i ^ p * τ ^ (i : ℕ)) Finset.univ
    (valuation_pow_mul_unif_pow_ne p hτ hdisc a)).1
  rw [← ha] at hsum
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      P.1.valuation (((i : ℕ) : C.F) * a i ^ p * τ ^ ((i : ℕ) - 1)) < 1 := by
    intro i hi
    by_cases hi0 : (i : ℕ) = 0
    · rw [hi0, Nat.cast_zero, zero_mul, zero_mul, map_zero]
      exact zero_lt_one
    · have hle := hsum i hi
      have hsplit : a i ^ p * τ ^ (i : ℕ) = a i ^ p * τ ^ ((i : ℕ) - 1) * τ := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
      rw [hsplit, map_mul] at hle
      have hX : P.1.valuation (a i ^ p * τ ^ ((i : ℕ) - 1)) < 1 := by
        by_contra hX
        push Not at hX
        have : P.1.valuation τ ≤ P.1.valuation (a i ^ p * τ ^ ((i : ℕ) - 1)) * P.1.valuation τ :=
          le_mul_of_one_le_left' hX
        exact absurd (lt_of_le_of_lt (this.trans hle) hlt) (lt_irrefl _)
      have hn : P.1.valuation (((i : ℕ) : C.F)) ≤ 1 :=
        (P.1.valuation_le_one_iff _).2 (natCast_mem P.1 _)
      rw [mul_assoc, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hn) hX
  have := Valuation.map_sum_lt' P.1.valuation zero_lt_one hterm
  rw [hS] at this
  exact lt_irrefl _ this

end PadicSections.G.Mv
