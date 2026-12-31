import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CyclicInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem isLocallyConstant_of_eq_one_on_open {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (φ : G →* P)
    (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) (h : ∀ u ∈ U, φ u = 1) : IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), by simpa using h1,
    fun y hy => ?_⟩
  have := h _ hy
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω]

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M] in
theorem intCast_zmod_eq_of_primitiveRoot_zpow_eq {N : ℕ} (hN : 0 < N) {ε : k} (hε : IsPrimitiveRoot ε N) {a b : ℤ}
    (h : algebraMap k Ω ε ^ a = algebraMap k Ω ε ^ b) : (a : ZMod N) = b := by
  rw [← map_zpow₀, ← map_zpow₀] at h
  have h1 := (algebraMap k Ω).injective h
  have h0 : ε ≠ 0 := hε.ne_zero hN.ne'
  have h2 : ε ^ (b - a) = 1 := by rw [zpow_sub₀ h0, h1, div_self (zpow_ne_zero _ h0)]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact (hε.zpow_eq_one_iff_dvd (b - a)).1 h2

theorem exists_apply_eq_primitiveRoot_pow_mul₂ {N : ℕ} (hN : 0 < N) {ε : k} (hε : IsPrimitiveRoot ε N) {s : Ω} (hs : s ≠ 0)
    (γ : Ω ≃ₐ[M] Ω) (hγ : γ (s ^ N) = s ^ N) : ∃ m : ℕ, γ s = algebraMap k Ω ε ^ m * s := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, h1, h2⟩ := exists_rootOfUnity_mul_of_pow_eq (k := k) hN hs (s := γ s) (by rw [← map_pow, hγ])
  obtain ⟨m, -, rfl⟩ := hε.eq_pow_of_pow_eq_one h1
  exact ⟨m, by rw [h2, map_pow]⟩

variable [IsGalois M Ω]

theorem exists_kummer_character₂ {N : ℕ} (hN : 0 < N) {ε : k} (hε : IsPrimitiveRoot ε N) {s : Ω} (hs : s ≠ 0)
    (hf : ∀ γ : Ω ≃ₐ[M] Ω, γ (s ^ N) = s ^ N) : ∃ χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod N),
      IsLocallyConstant χ ∧ ∀ (γ : Ω ≃ₐ[M] Ω) (m : ℤ), γ s = algebraMap k Ω ε ^ m * s →
        χ γ = Multiplicative.ofAdd (m : ZMod N) := by
  choose μ hμ using fun γ : Ω ≃ₐ[M] Ω => exists_apply_eq_primitiveRoot_pow_mul₂ (k := k) hN hε hs γ (hf γ)
  have key : ∀ (γ : Ω ≃ₐ[M] Ω) (m : ℤ), γ s = algebraMap k Ω ε ^ m * s → (μ γ : ZMod N) = m := by
    intro γ m h
    have h2 : algebraMap k Ω ε ^ ((μ γ : ℕ) : ℤ) * s = algebraMap k Ω ε ^ m * s := by
      rw [zpow_natCast, ← hμ γ, h]
    have h3 := intCast_zmod_eq_of_primitiveRoot_zpow_eq hN hε (mul_right_cancel₀ hs h2)
    exact_mod_cast h3
  have keyN : ∀ (γ : Ω ≃ₐ[M] Ω) (m : ℕ), γ s = algebraMap k Ω ε ^ m * s → (μ γ : ZMod N) = m :=
    fun γ m h => by have := key γ m (by rw [zpow_natCast]; exact h); exact_mod_cast this
  let χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod N) :=
    { toFun := fun γ => Multiplicative.ofAdd (μ γ : ZMod N)
      map_one' := by rw [keyN 1 0 (by simp)]; simp
      map_mul' := fun γ γ' => by
        rw [keyN (γ * γ') (μ γ + μ γ') (by
          rw [AlgEquiv.mul_apply, hμ γ', map_mul, map_pow, algEquiv_fixes_constant, hμ γ]; ring)]
        rw [Nat.cast_add, ofAdd_add] }
  refine ⟨χ, isLocallyConstant_of_eq_one_on_open χ {σ : Ω ≃ₐ[M] Ω | σ s = s} (open_eval (F := M) s fun w => w = s) rfl fun u hu => ?_,
    fun γ m h => congrArg Multiplicative.ofAdd (key γ m h)⟩
  show Multiplicative.ofAdd (μ u : ZMod N) = 1
  rw [keyN u 0 (by simpa using hu)]; simp

theorem exists_congruentToConstant_of_unit {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {w : Ω}
    (hw : O.valuation w = 1) : ∃ c : k, c ≠ 0 ∧ congruentToConstant O w c := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨-, -, -, -, -, -, -, -, hres, -⟩ := stabiliser_action_finite_level (k := k) hO ht
    (FiniteGaloisIntermediateField.adjoin M {w}).toIntermediateField
  exact hres w (FiniteGaloisIntermediateField.subset_adjoin _ {w} rfl) hw

theorem stabiliser_fixes_root_of_unit {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {N : ℕ}
    (hN : 0 < N) {w : Ω} (hw : O.valuation w = 1) {δ : Ω ≃ₐ[M] Ω} (hδ : stabilisesValuationRing O δ)
    (hf : δ (w ^ N) = w ^ N) : δ w = w := by
  have hk : ∀ c : k, algebraMap k Ω c ∈ O := fun c => by
    rw [IsScalarTower.algebraMap_apply k M Ω, ← ValuationSubring.mem_comap, hO]; exact V.2.1 c
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero] at hw; exact zero_ne_one hw
  obtain ⟨c, hc0, hc⟩ := exists_congruentToConstant_of_unit hO hw
  obtain ⟨ζ, -, hζ⟩ := exists_rootOfUnity_mul_of_pow_eq (k := k) hN hw0 (s := δ w) (by rw [← map_pow, hf])
  have h1 := acts_unit hk hδ hc0 hc
  unfold actsByConstant at h1
  rw [hζ, mul_div_cancel_right₀ _ hw0] at h1
  rw [hζ, eq_of_congruentToConstant_algebraMap hk h1, map_one, one_mul]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
