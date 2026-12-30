import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.LogarithmicDerivative

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem trace_logDeriv_principal_part_finite (e f : F) (hf : f ≠ 0) (α : k) (ev : Place k F → k)
    (hev : ∀ Q : Place k F, LiesOver Q (X - C α) → Q.1.valuation (e - algebraMap k F (ev Q)) < 1) :
    ¬ (X - C α) ∣ (Algebra.trace (RatFunc k) F (e * dx k F f / f) -
      RatFunc.C (∑ᶠ Q ∈ {Q : Place k F | LiesOver Q (X - C α)}, (ord Q f : k) * ev Q) /
        (RatFunc.X - RatFunc.C α)).denom := by
  have hp : (X - C α).Monic := monic_X_sub_C α
  have hirr : Irreducible (X - C α) := irreducible_X_sub_C α
  have hpr : Prime (X - C α) := hirr.prime
  set T := Algebra.trace (RatFunc k) F (e * dx k F f / f) with hT
  set s := ∑ᶠ Q ∈ {Q : Place k F | LiesOver Q (X - C α)}, (ord Q f : k) * ev Q with hs
  set l : F := algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X - C α)) with hl
  have hl0 : l ≠ 0 := by
    rw [hl]
    intro h
    rw [map_eq_zero_iff _ (algebraMap (RatFunc k) F).injective,
      map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
    exact X_sub_C_ne_zero α h
  have hint : ∀ Q : Place k F, LiesOver Q (X - C α) → l * (e * dx k F f / f) ∈ Q.1 := by
    intro Q hQ
    have he : e ∈ Q.1 := by
      have h1 : e - algebraMap k F (ev Q) ∈ Q.1 := (Q.1.valuation_le_one_iff _).mp (hev Q hQ).le
      have := add_mem h1 (Q.2.1 (ev Q))
      rwa [sub_add_cancel] at this
    have hlo : ord Q l ≠ 0 := by
      rcases (val_lt_one_iff Q l).mp hQ with h | h
      · exact absurd h hl0
      · omega
    have h2 := mul_logDeriv_mem_place Q hlo (dx_X_sub_C_eq_one α) hf
    have e2 : l * (e * dx k F f / f) = e * (l * (dx k F f / f)) := by ring
    rw [e2]
    exact mul_mem he h2
  have hTr : Algebra.trace (RatFunc k) F (l * (e * dx k F f / f)) = (RatFunc.X - RatFunc.C α) * T := by
    rw [hl, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, X_sub_C_eq_algebraMap_polynomial]
  have hmem : (RatFunc.X - RatFunc.C α) * T ∈ cutFin (X - C α) hpr := by
    rw [← hTr]
    exact cut_trace_mem (cutFin (X - C α) hpr) _ (fun W hW => by
      by_cases hne : W = ⊤
      · rw [hne]; trivial
      · obtain ⟨V, rfl, hV⟩ := cut_place_of_fin hp hirr W hW hne
        exact hint V hV)
  have hfin := finite_liesOver_thm (k := k) (F := F) hp hirr
  have hres : res (X - C α) T = s := by
    rw [hT, ← sum_placeResidue_liesOver hp hirr (e * dx k F f / f), hs,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Set.Finite.mem_toFinset] at hQ
    exact res_mul_logDeriv_eq_ord_mul Q hf (hev Q hQ)
  have hXC0 : (RatFunc.X - RatFunc.C α : RatFunc k) ≠ 0 := by
    rw [X_sub_C_eq_algebraMap_polynomial, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_sub_C_ne_zero α
  set g := T - RatFunc.C s / (RatFunc.X - RatFunc.C α) with hg
  have h1 : (RatFunc.X - RatFunc.C α) * g ∈ cutFin (X - C α) hpr := by
    have e4 : (RatFunc.X - RatFunc.C α) * g = (RatFunc.X - RatFunc.C α) * T - RatFunc.C s := by
      rw [hg, mul_sub, mul_div_cancel₀ _ hXC0]
    rw [e4]
    refine sub_mem hmem ?_
    rw [← RatFunc.algebraMap_eq_C]
    exact cutFin_const hpr s
  have h2 : res (X - C α) g = 0 := by
    have e3 : RatFunc.C s / (RatFunc.X - RatFunc.C α) = s • (algebraMap k[X] (RatFunc k) (X - C α))⁻¹ := by
      rw [X_sub_C_eq_algebraMap_polynomial, Algebra.smul_def, RatFunc.algebraMap_eq_C, div_eq_mul_inv]
    rw [hg, principal_res_sub hp hirr, e3, principal_res_smul hp hirr, res_X_sub_C_inv_thm, hres,
      mul_one, sub_self]
  exact (cutFin_mem_iff hpr g).mp (mem_cutFin_of_simple_pole_res_eq_zero α h1 h2)

theorem trace_logDeriv_intDegree_le (e f : F) (hf : f ≠ 0) (m : ℕ)
    (hm : ∀ Q : Place k F, LiesOverInfty Q → e / algebraMap (RatFunc k) F RatFunc.X ^ m ∈ Q.1) :
    Algebra.trace (RatFunc k) F (e * dx k F f / f) = 0 ∨
      (Algebra.trace (RatFunc k) F (e * dx k F f / f)).intDegree ≤ (m : ℤ) - 1 := by
  set T := Algebra.trace (RatFunc k) F (e * dx k F f / f) with hT
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  set c : RatFunc k := RatFunc.X / RatFunc.X ^ m with hc
  have hint : ∀ Q : Place k F, LiesOverInfty Q → algebraMap (RatFunc k) F c * (e * dx k F f / f) ∈ Q.1 := by
    intro Q hQ
    have hxo : ord Q (algebraMap (RatFunc k) F RatFunc.X) ≠ 0 := by
      intro h0
      have hmem : algebraMap (RatFunc k) F RatFunc.X ∈ Q.1 := (mem_iff_ord Q _).mpr h0.ge
      have := (Q.1.valuation_le_one_iff _).mpr hmem
      exact absurd hQ (not_lt.mpr this)
    have h1 := mul_logDeriv_mem_place Q hxo dx_X_eq_one hf
    have e2 : algebraMap (RatFunc k) F c * (e * dx k F f / f) =
        (e / algebraMap (RatFunc k) F RatFunc.X ^ m) * (algebraMap (RatFunc k) F RatFunc.X * (dx k F f / f)) := by
      rw [hc, map_div₀, map_pow]; ring
    rw [e2]
    exact mul_mem (hm Q hQ) h1
  have hTr : Algebra.trace (RatFunc k) F (algebraMap (RatFunc k) F c * (e * dx k F f / f)) = c * T := by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have hmem : c * T ∈ (cutInf : ValuationSubring (RatFunc k)) := by
    rw [← hTr]
    exact cut_trace_mem (cutInf : ValuationSubring (RatFunc k)) _ (fun W hW => by
      by_cases hne : W = ⊤
      · rw [hne]; trivial
      · obtain ⟨V, rfl, hV⟩ := cut_place_of_inf W hW hne
        exact hint V hV)
  rw [cutInf_mem_iff] at hmem
  by_cases hT0 : T = 0
  · left; exact hT0
  right
  have hc0 : c ≠ 0 := div_ne_zero hX0 (pow_ne_zero _ hX0)
  rcases hmem with h | h
  · exact absurd h (mul_ne_zero hc0 hT0)
  rw [RatFunc.intDegree_mul hc0 hT0] at h
  have hcd : c.intDegree = 1 + -(m : ℤ) := by
    rw [hc, div_eq_mul_inv, RatFunc.intDegree_mul hX0 (inv_ne_zero (pow_ne_zero _ hX0)), RatFunc.intDegree_inv,
      RatFunc.intDegree_X, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  omega

theorem traceLogDerivPrincipalParts_holds₂ : TraceLogDerivPrincipalParts k F := fun e f hf =>
  ⟨fun α ev hev => trace_logDeriv_principal_part_finite e f hf α ev hev, fun m hm => trace_logDeriv_intDegree_le e f hf m hm⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
