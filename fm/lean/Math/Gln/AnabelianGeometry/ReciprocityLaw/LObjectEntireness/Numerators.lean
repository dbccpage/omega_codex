import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Extension
open scoped Polynomial PowerSeries

theorem value_unique {P S A k : Type} [Ring A] [CommRing k] [Finite S] {x : K₁ (MvPowerSeries P A)}
    {r : A → Matrix S S k} {Z Z' : MvPowerSeries P k} (h : HasValue x r Z) (h' : HasValue x r Z') :
    Z = Z' := by
  obtain ⟨D, rfl, h⟩ := h
  obtain ⟨D', rfl, h'⟩ := h'
  have : D.toHomUnits = D'.toHomUnits := Abelianization.hom_ext _ _
    (PresentedGroup.ext fun ⟨n, g⟩ => Units.ext ((h n g).trans (h' n g).symm))
  exact congrArg (fun D => (D x).val) this

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime] {Y : X.Level}
  {v : Place K} (η : GaloisGroup K → ℤ_[p]ˣ)

def elementary (r : Above Y.L v → Y.R) : ℚ_[p]⟦X⟧ :=
  ∏ᶠ w, Y.elementaryFactor η (r w) (.X ^ w.1.asIdeal.inertiaDeg (𝓞 K))

theorem coe_induced (Q : Above Y.L v → ℚ_[p][X]) : (induced Q : ℚ_[p]⟦X⟧) =
    ∏ᶠ w, (Q w).aeval (.X ^ w.1.asIdeal.inertiaDeg (𝓞 K) : ℚ_[p]⟦X⟧) := by
  have := finite_above Y.L v
  have := Fintype.ofFinite (Above Y.L v)
  refine Polynomial.eval₂_C_X_eq_coe.symm.trans ?_
  change Polynomial.aeval (.X : ℚ_[p]⟦X⟧) (induced Q) = _
  simp [induced, finprod_eq_prod_of_fintype, Polynomial.aeval_comp]

theorem isIdempotentElem_elementary (r : Above Y.L v → Y.R) :
    IsIdempotentElem (elementary η r).constantCoeff := by
  have step (a b : ℚ_[p]⟦X⟧) (ha : IsIdempotentElem a.constantCoeff)
      (hb : IsIdempotentElem b.constantCoeff) : IsIdempotentElem (a * b).constantCoeff := by
    simpa only [map_mul] using ha.mul hb
  refine finprod_induction _ (by simp [IsIdempotentElem]) step fun w => step _ _ ?_ ?_
  · refine finprod_mem_induction _ (by simp [IsIdempotentElem]) step fun O _ => ?_
    by_cases h : O.ncard = 0 <;> simp [IsIdempotentElem, (Above.inertiaDeg_pos w).ne', h]
  · simp [IsIdempotentElem, (Above.inertiaDeg_pos w).ne']

variable {η} {ε : GaloisGroup K →ₜ* ℤ_[p]ˣ} {V : Y.Layer p}
  {x : K₁ (MvPowerSeries (Place K) (CompletedGroupRing p X.E))}
  (value : ∃ Z, HasValue x (CompletedGroupRing.permutation p Y.R) Z ∧ V.IsZetaFunction ε Z)
include value

theorem exists_factors : ∃ z : Place K → ℚ_[p]⟦X⟧, (∀ v, (z v).constantCoeff = 1) ∧
    (∀ η v (P : ℚ_[p][X]), Y.HasNumerator η x v P ↔ ∃ r : Above Y.L v → Y.R,
      (∀ w, IsFrobenius w.1 (Y.proj (r w))) ∧ z v = (P : ℚ_[p]⟦X⟧) * elementary η r) ∧
    ∀ᶠ v in cofinite, ∃ r : Above Y.L v → Y.R, (∀ w, IsFrobenius w.1 (Y.proj (r w))) ∧
      z v = ((induced fun w => (V.ρ (Y.proj (r w))).val.charpolyRev : ℚ_[p][X]) : ℚ_[p]⟦X⟧) *
        elementary ε r := by
  obtain ⟨_, hZ, z, rfl, one, h⟩ := value
  refine ⟨z, one, fun η v P => ?_, h.mono fun v ⟨r, hr, h⟩ => ⟨r, hr, ?_⟩⟩
  · have hz : PowerSeries.mk (fun i => (eulerProduct z).coeff (.single v i)) = z v := by
      ext i
      rw [PowerSeries.coeff_mk]
      exact Finsupp.prod_single_index (h := fun v i => (z v).coeff i) (by simpa using one v)
    rw [← hz]
    exact ⟨fun ⟨Z, h, hr⟩ => value_unique h hZ ▸ hr, fun hr => ⟨_, hZ, hr⟩⟩
  · have := finite_above Y.L v
    rw [h, coe_induced, elementary, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    exact finprod_congr fun w => mul_assoc _ _ _

theorem coeff_numerator {P : ℚ_[p][X]} (h : Y.HasNumerator η x v P) : P.coeff 0 = 1 := by
  obtain ⟨z, one, hz, -⟩ := exists_factors value
  obtain ⟨r, -, h⟩ := (hz η v P).1 h
  have one := one v
  rw [h, map_mul, Polynomial.constantCoeff_coe] at one
  obtain h | h := IsIdempotentElem.iff_eq_zero_or_one.1 (isIdempotentElem_elementary η r) <;>
    simp_all

theorem eventually_hasNumerator_iff (unramified : ElementaryUnramified) (hX : X.IsHyperbolic) :
    ∀ᶠ v : Place K in cofinite, ∃ σ : Above Y.L v → GaloisGroup Y.L, (∀ w, IsFrobenius w.1 (σ w)) ∧
      ∀ P, Y.HasNumerator ε x v P ↔ P = induced fun w => (V.ρ (σ w)).val.charpolyRev := by
  obtain ⟨z, one, hz, h⟩ := exists_factors value
  filter_upwards [h, eventually_above K (unramified K X hX p ε Y)] with v ⟨r, hr, h⟩ same
  refine ⟨_, hr, fun P => (hz ε v P).trans ⟨fun ⟨r', hr', h'⟩ => ?_, fun hP => ⟨r, hr, hP ▸ h⟩⟩⟩
  rw [show elementary ε r' = elementary ε r from
    finprod_congr fun w => congrFun (same w _ _ (hr' w) (hr w)) _] at h'
  exact Polynomial.coe_injective _
    (mul_right_cancel₀ (fun h₀ => by simpa [h, h₀] using one v) (h'.symm.trans h))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
