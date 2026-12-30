import Gln.AnabelianGeometry.PadicSection.Basic.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} {a : X.Ω} {v w : ValuationSubring X.Ω}

theorem mem_iff_spectralNorm_le {E : Type} [Field E] [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E]
    {v : ValuationSubring E} (hv : ∀ c : ℚ_[p], algebraMap ℚ_[p] E c ∈ v ↔ ‖c‖ ≤ 1) (a : E) :
    a ∈ v ↔ spectralNorm ℚ_[p] E a ≤ 1 := by
  let := spectralNorm.normedField ℚ_[p] E
  have key (b : E) (hb : ‖b‖ ≤ 1) : b ∈ v := by
    have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b)
    have hl : (minpoly ℚ_[p] b).map (algebraMap ℚ_[p] E) ∈ Polynomial.lifts (algebraMap v E) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
        ⟨⟨_, (hv _).2 ((spectralValue_le_one_iff hm).1 hb n)⟩, (Polynomial.coeff_map _ n).symm⟩
    obtain ⟨P, hP, -, hPm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hm.map _)
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v) (x := b)
      ⟨P, hPm, by rw [← Polynomial.eval_map, hP]; simp⟩
    exact hc ▸ c.2
  refine ⟨fun ha => not_lt.1 fun h : 1 < ‖a‖ => ?_, key a⟩
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖algebraMap ℚ_[p] E c‖ h
  refine hc.not_ge ((hv c).1 ?_)
  rw [← div_mul_cancel₀ (algebraMap ℚ_[p] E c) (pow_ne_zero n (norm_pos_iff.1 (one_pos.trans h)))]
  refine mul_mem (key _ ?_) (pow_mem ha n)
  rw [norm_div, norm_pow]
  exact div_le_one_of_le₀ hn.le (by positivity)

variable (X) in
theorem exists_isPadic : ∃ v, X.IsPadic v := by
  let := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  obtain ⟨v, hv⟩ := exists_comap_eq (E := X.Ω) (NormedField.valuation (K := ℚ_[p])).valuationSubring
  exact ⟨v, fun a => SetLike.ext_iff.1 hv a⟩

theorem IsPadic.smul (h : X.IsPadic v) (σ : X.Galois) : X.IsPadic (σ • v) := fun a => by
  rw [← apply_algebraMap σ, apply_mem_smul, h a]

theorem IsTypeTwo.smul (h : X.IsTypeTwo v) (σ : X.Galois) : X.IsTypeTwo (σ • v) := by
  obtain ⟨t, ht⟩ := h.transcendental
  refine ⟨h.isPadic.smul σ, σ t, fun P hP => ?_⟩
  have := (valuation_smul_eq_iff (σ := σ)).2 ((ht P hP).trans (map_one v.valuation).symm)
  rw [map_one, map_one] at this
  rw [← this]
  exact congrArg _ (Polynomial.aeval_algHom_apply (σ : X.Ω →+* X.Ω).toIntAlgHom t P)

theorem IsPadic.natCast_mem_nonunits (h : X.IsPadic v) {n : ℕ} : (n : X.Ω) ∈ v.nonunits ↔ p ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have := h (n : ℚ_[p])⁻¹
  simp only [map_inv₀, map_natCast] at this
  rw [v.mem_nonunits_iff_or, or_iff_right (Nat.cast_ne_zero.2 hn), this, not_le, norm_inv,
    one_lt_inv₀ (by simpa using hn), Padic.norm_natCast_lt_one_iff]

theorem IsPadic.charP (h : X.IsPadic v) : CharP (IsLocalRing.ResidueField v) p := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (IsLocalRing.residue v), IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  exact h.natCast_mem_nonunits

theorem IsPadic.mem_iff (hv : X.IsPadic v) (hw : X.IsPadic w) (ha : IsAlgebraic X.k a) :
    a ∈ v ↔ a ∈ w := by
  let := ((algebraMap X.k X.constants).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.constants := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic ℚ_[p] X.constants := .trans ℚ_[p] X.k _
  have key {u} (hu : X.IsPadic u) := mem_iff_spectralNorm_le (p := p)
    (v := u.comap (algebraMap X.constants X.Ω)) hu ⟨a, mem_algebraicClosure_iff.2 ha⟩
  exact (key hv).trans (key hw).symm

theorem IsPadic.valuation_apply (hv : X.IsPadic v) (σ : X.Galois) (ha : IsAlgebraic X.k a) :
    v.valuation (σ a) = v.valuation a := by
  have key (σ : X.Galois) (a : X.constants) : v.valuation (σ a) ≤ v.valuation (a : X.Ω) := by
    rcases eq_or_ne (a : X.Ω) 0 with h0 | h0
    · simp [h0]
    let := ((algebraMap X.k X.constants).comp (algebraMap ℚ_[p] X.k)).toAlgebra
    have : IsScalarTower ℚ_[p] X.k X.constants := .of_algebraMap_eq' rfl
    have : Algebra.IsAlgebraic ℚ_[p] X.constants := .trans ℚ_[p] X.k _
    rw [← div_le_one₀ (v.valuation.pos_iff.2 h0), ← map_div₀, v.valuation_le_one_iff,
      ← coe_restrictConstants]
    refine (mem_iff_spectralNorm_le (p := p) (v := v.comap (algebraMap X.constants X.Ω)) hv
      (X.restrictConstants σ a / a)).2 ?_
    have h := spectralNorm_eq_of_equiv ((X.restrictConstants σ).restrictScalars ℚ_[p]) a
    let := spectralNorm.normedField ℚ_[p] X.constants
    exact (norm_div (X.restrictConstants σ a) a).trans_le (div_le_one_of_le₀ h.ge (norm_nonneg a))
  refine (key σ ⟨a, mem_algebraicClosure_iff.2 ha⟩).antisymm ?_
  simpa using key σ⁻¹ ⟨σ a, mem_algebraicClosure_iff.2 ((isAlgebraic_apply_iff σ).2 ha)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Curve
