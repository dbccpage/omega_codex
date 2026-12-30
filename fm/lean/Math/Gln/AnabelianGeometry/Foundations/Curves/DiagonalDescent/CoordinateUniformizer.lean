import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.GenericParameter
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.DerivativePoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.AlgebraicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_eq_one_at_genericPoint₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) (hf0 : f ≠ 0) :
    P.1.valuation f = 1 := by
  have hle : P.1.valuation f ≤ 1 := (P.1.valuation_le_one_iff _).2 (PadicSections.G.mem_place_of_genericPoint C L P hP f hf)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  by_cases hc : f ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨a, -, rfl⟩ := hc
    have := PadicSections.G.eq_zero_of_valuation_algebraMap_lt_one₃ C P hlt
    subst this
    exact hf0 (map_zero _)
  · exact hP f hf hc ⟨PadicSections.G.mem_place_of_genericPoint C L P hP f hf, 0, zero_mem _, by simpa using hlt⟩

theorem exists_uniformizer_deriv_unit_at_genericPoint {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hDe2 : DerivationStatementTwo) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) :
    ∃ τ : C.F, B.IsUnif P τ ∧ P.1.valuation (Δ.dr τ) = 1 ∧ Δ.K₀ P = 0 := by
  obtain ⟨t, htF, -, hτ⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 P
  have hdr : Δ.dr (t - algebraMap Ω C.F (C.vl P t)) = Δ.dr t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hFt : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl htF)
  have hdrF : Δ.dr t ∈ C.FunctionSubfieldOver (k0 K k Ω) := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 t hFt
  have hne : Δ.dr t ≠ 0 := hdr ▸ derivation_uniformizer_ne_zero₂ Δ hτ
  have h1 := valuation_eq_one_at_genericPoint₂ C _ P hP _ hdrF hne
  have hK := Δ.hK P _ hτ
  rw [hdr, h1] at hK
  have g0 := valuation_unif_pos hτ
  have hinj := (zpow_right_strictAnti₀ g0 hτ.1).injective
  have h2 : -(Δ.K₀ P) = 0 := hinj (by simp only [zpow_zero]; exact hK.symm)
  exact ⟨_, hτ, by rw [hdr, h1], by omega⟩

theorem coordinateParameterAtGenericPoint_holds (hDe2 : DerivationStatementTwo) : CoordinateParameterAtGenericPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ P hP
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := functionField_charP C p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  obtain ⟨τ, hτ, hdrτ, -⟩ := exists_uniformizer_deriv_unit_at_genericPoint hp hU hDe2 C hC Δ P hP
  obtain ⟨-, hB, -, -⟩ := hDe2 p K k Ω hp hU C hC Δ
  have hF0 : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  have hreg := PadicSections.G.mem_place_of_genericPoint C _ P hP _ hF0
  refine ⟨hF0, hreg, ?_⟩
  set u := Δ.t₀ - algebraMap Ω C.F (C.vl P Δ.t₀) with hu
  have hu1 : P.1.valuation u < 1 := PadicSections.G.valuation_sub_value_lt_one_of_uniformizer C hcj hun P hreg
  have hdru : Δ.dr u = 1 := by rw [hu, map_sub, Derivation.map_algebraMap, sub_zero, Δ.h₁]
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
    rw [hdru, map_one, map_mul, hdrτ, one_mul] at h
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
