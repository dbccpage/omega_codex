import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaOnRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem valuation_eq_one_of_isAlgebraic₃ {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω} (hz : IsAlgebraic K z)
    (h0 : z ≠ 0) : O.valuation z = 1 := by
  have h1 : z ∈ O := ge_int_mem hK hz.isIntegral
  have h2 : z⁻¹ ∈ O := ge_int_mem hK (IsAlgebraic.inv_iff.2 hz).isIntegral
  rw [← O.valuation_le_one_iff] at h1 h2
  rw [map_inv₀] at h2
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have h3 : 1 < (O.valuation z)⁻¹ := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (by simpa using h0), hlt⟩
  exact absurd h2 (not_le.2 h3)

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem valuation_eq_one_of_pow₄ {O : ValuationSubring Ω} {w : Ω} {n : ℕ} (hn : 0 < n) (h : O.valuation (w ^ n) = 1) :
    O.valuation w = 1 := by
  rw [map_pow] at h
  rcases lt_trichotomy (O.valuation w) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ zero_le h1 hn.ne'
    rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := one_lt_pow₀ h1 hn.ne'
    rw [h] at this; exact absurd this (lt_irrefl _)

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem valuation_add_eq_one_of_lt_one₂ {O : ValuationSubring Ω} {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b = 1) :
    O.valuation (a + b) = 1 := by
  rw [(O.valuation).map_add_eq_of_lt_right (by rw [hb]; exact ha), hb]

omit [CharZero K] in
theorem valuation_X_sub_eq_one_of_ne {O : ValuationSubring Ω} {a b : Ω} (h : IsPlaceOverPoint K O a) (hb : IsAlgebraic K b) (hab : a ≠ b) :
    O.valuation (algebraMap (RatFunc K) Ω RatFunc.X - b) = 1 := by
  have e : algebraMap (RatFunc K) Ω RatFunc.X - b = (algebraMap (RatFunc K) Ω RatFunc.X - a) + (a - b) := by ring
  rw [e]
  exact valuation_add_eq_one_of_lt_one₂ ((ValuationSubring.mem_nonunits_iff _).1 h.2.2) (valuation_eq_one_of_isAlgebraic₃ h.2.1 (h.1.sub hb) (sub_ne_zero.2 hab))

theorem comap_ne_top_of_isPlaceOverPoint {O : ValuationSubring Ω} {a : Ω} (h : IsPlaceOverPoint K O a) :
    O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤ := by
  obtain ⟨-, -, hne, -⟩ := ge_at h
  exact hne

omit [CharZero K] in
theorem comap_ne_top_of_place_at_infinity {O : ValuationSubring Ω} (h : AtI K O) : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤ := by
  intro e
  have : (RatFunc.X : RatFunc (AA K Ω)) ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := by rw [e]; trivial
  rw [ValuationSubring.mem_comap, ge_phi_X] at this
  exact h.2 this

theorem inertia_fixes_root_of_fixed_unit₂ {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) {n : ℕ}
    (hn : 0 < n) {w : Ω} (hw : O.valuation (w ^ n) = 1) (hf : γ (w ^ n) = w ^ n) : γ w = w := by
  have := ge_gal (K := K) (Ω := Ω)
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  exact stabiliser_fixes_root_of_unit (V := pl O hK hne) rfl hn (valuation_eq_one_of_pow₄ hn hw) (δ := kap γ hγ.1) hγ.2 hf

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
