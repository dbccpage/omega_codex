import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.AlgebraicElementsAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.RootAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem valuation_algebraic_eq_one {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω} (hz : IsAlgebraic K z)
    (h0 : z ≠ 0) : O.valuation z = 1 := by
  have h1 := (O.valuation_le_one_iff z).2 (lc_alg_mem hK hz)
  have h3 : ¬ O.valuation z < 1 := fun h ↦ lc_alg_unit hK hz h0 ((O.mem_nonunits_iff).2 h)
  exact le_antisymm h1 (not_lt.1 h3)

omit [Algebra K Ω] [CharZero K] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem valuation_unit_add_eq_one {O : ValuationSubring Ω} {x y : Ω} (hx : O.valuation x = 1) (hy : O.valuation y < 1) :
    O.valuation (x + y) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact hy), hx]

omit [Algebra K Ω] [CharZero K] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem valuation_root_eq_one {O : ValuationSubring Ω} {N : ℕ} (hN : N ≠ 0) {w : Ω} (h : O.valuation (w ^ N) = 1) :
    O.valuation w = 1 := by
  rw [map_pow] at h
  rcases lt_trichotomy (O.valuation w) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hN))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hN))

theorem inertia_fixes_unit_of_fixes_pow {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ)
    {N : ℕ} (hN : 0 < N) {w : Ω} (hw : O.valuation w = 1) (hf : γ (w ^ N) = w ^ N) : γ w = w := by
  have := ge_gal (K := K) (Ω := Ω)
  exact stabiliser_fixes_root_of_unit (k := AA K Ω) (M := RatFunc (AA K Ω)) (V := pl O hK hne) rfl hN hw (δ := kap γ hγ.1) hγ.2 hf

theorem inertia_fixes_roots_X_sub_of_ne {O : ValuationSubring Ω} {a : Ω} (hO : IsPlaceOverPoint K O a) {c : K} (hc : a ≠ algebraMap K Ω c)
    {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) {M : ℕ+} {r : Ω}
    (hr : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω c) : γ r = r := by
  obtain ⟨a', rfl, hne, -⟩ := ge_at hO
  have hv : O.valuation (r ^ (M : ℕ)) = 1 := by
    rw [hr, show algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω c = (algebraMap (AA K Ω) Ω a' - algebraMap K Ω c)
      + (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a') by ring]
    exact valuation_unit_add_eq_one (valuation_algebraic_eq_one hO.2.1 (hO.1.sub (isAlgebraic_algebraMap c)) (sub_ne_zero.2 hc))
      ((O.mem_nonunits_iff).1 hO.2.2)
  refine inertia_fixes_unit_of_fixes_pow hO.2.1 hne hγ M.pos (valuation_root_eq_one M.ne_zero hv) ?_
  rw [hr, map_sub, AlgEquiv.commutes, hγ.1 _ (isAlgebraic_algebraMap c)]

theorem exists_isPlaceOverPoint (a : AA K Ω) : ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O (algebraMap (AA K Ω) Ω a) := by
  obtain ⟨V, hV⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.in_exists_zero (k := AA K Ω) a
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) V.1
  obtain ⟨h1, h2⟩ := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.in_one_le_iff V (xm_ne_zero a)).1 (by unfold xm; omega)
  refine ⟨O, mem_algebraicClosure_iff.1 a.2, fun c ↦ ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply K (AA K Ω) Ω, IsScalarTower.algebraMap_apply (AA K Ω) (RatFunc (AA K Ω)) Ω,
      ← ValuationSubring.mem_comap, hO]
    exact V.2.1 _
  · rw [← algebraMap_xm_eq_X_sub, ValuationSubring.mem_nonunits_iff_or]
    refine Or.inr fun h ↦ h2 ?_
    rw [← hO, ValuationSubring.mem_comap, map_inv₀]
    exact h

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
