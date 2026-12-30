import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.DegreeZeroDivisible

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

theorem exists_eq_smul_add_principal_of_deg_eq_zero (p : ℕ) [Fact p.Prime] (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (D : Dv k M) (hD : deg D = 0) :
    ∃ (D1 : Dv k M) (f : M), f ≠ 0 ∧ D = (p : ℤ) • D1 + dv k f := by
  obtain ⟨A, u, hu, hA⟩ := lift_mem_divisibleModPrincipal p H B D hD
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdA : deg A = 0 := by
    have h1 := congrArg deg hA
    rw [ex_deg, hD, deg_add, deg_smul, deg_principal_divisor_eq_zero₂, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hp0
  obtain ⟨R, hR, hm⟩ := exists_places_lowering_dimension H.ext (dw k' (1 : M') - A) (gen k' M')
  have hd0 : deg (A + ex_up H.ext R) = gen k' M' := by rw [deg_add, hdA, ex_deg, hR, zero_add]
  have hl : dm k' (LL (A + ex_up H.ext R)) = 1 := by
    have h1 := riemann_roch₂ A
    have h2 := riemann_roch₂ (A + ex_up H.ext R)
    have h3 := dim_riemannRoch_le_deg_add_one (D := A) (by omega)
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub] at h1 h2
    rw [sub_add_eq_sub_sub] at h2
    omega
  obtain ⟨v, hv, hX⟩ := exists_effective_of_deg_eq_genus hd0
  have hc := hasOnlyConstantSections_of_dim_eq_one _ hX (by rw [dim_riemannRoch_add_principal _ hv, hl])
  obtain ⟨X, hXe⟩ : ∃ X, X = A + ex_up H.ext R + dv k' v := ⟨_, rfl⟩
  rw [← hXe] at hX hc
  have hne : ∀ (τ : k' ≃ₐ[k] k') {z : M'}, z ≠ 0 → act τ z ≠ 0 := fun τ z hz => (map_ne_zero _).mpr hz
  have hnew : ∀ φ : M →ₐ[k] k', X (embeddingPlace H.ext φ) = 0 := fun φ => by
    by_contra hφ
    refine transcendental_adjoin_empty_apply_X φ (isAlgebraic_of_translates_pTorsion p H B ∅ X hX hc (fun τ _ => ⟨u / act τ u * (act τ v / v) ^ p,
      mul_ne_zero (div_ne_zero hu (hne τ hu)) (pow_ne_zero _ (div_ne_zero (hne τ hv) hv)), ?_⟩) φ hφ)
    have h1 := congrArg (constantActDivisor act τ) hA
    rw [constantActDivisor_lift H, constantActDivisor_add, constantActDivisor_smul H, divisorAction_principalDivisor H, hA] at h1
    rw [principalDivisor_mul₂ (div_ne_zero hu (hne τ hu)) (pow_ne_zero _ (div_ne_zero (hne τ hv) hv)), principalDivisor_pow,
      principalDivisor_div hu (hne τ hu), principalDivisor_div (hne τ hv) hv, hXe, constantActDivisor_add, constantActDivisor_add, constantActDivisor_lift H, divisorAction_principalDivisor H]
    simp only [smul_sub, smul_add]
    rw [eq_sub_of_add_eq h1.symm]
    abel
  obtain ⟨X0, hX0⟩ : ∃ X0 : Dv k M, X = ex_up H.ext X0 := by
    refine ⟨X.comapDomain (pt_up H.ext) (ex_up_inj H.ext).injOn,
      ex_eq_up H.ext _ _ (fun V' V hV => ?_) fun V' hV => ?_⟩
    · rw [pt_up_eq H.ext hV, Finsupp.comapDomain_apply]
    · rcases place_eq_lift_or_embeddingPlace H.ext V' with ⟨W, rfl⟩ | ⟨χ, rfl⟩
      · exact absurd (pt_up_over H.ext W) (hV W)
      · exact hnew χ
  have hw : v ^ p / u ≠ 0 := div_ne_zero (pow_ne_zero _ hv) hu
  have hE : ex_up H.ext ((p : ℤ) • (X0 - R) - D) = 0 + dv k' (v ^ p / u) := by
    have h1 : ex_up H.ext ((p : ℤ) • (X0 - R)) = (p : ℤ) • ex_up H.ext (X0 - R) := Finsupp.mapDomain_smul _ _
    rw [ex_sub, h1, ex_sub, ← hX0, hXe, hA, principalDivisor_div (pow_ne_zero _ hv) hu, principalDivisor_pow]
    simp only [smul_sub, smul_add]
    abel
  have h2 : dm k' (LL (ex_up H.ext ((p : ℤ) • (X0 - R) - D))) = dm k (LL ((p : ℤ) • (X0 - R) - D)) :=
    (ex_delta_zero H.ext _).2
  have h3 := ex_deg H.ext ((p : ℤ) • (X0 - R) - D)
  rw [hE, deg_add, deg_zero, deg_principal_divisor_eq_zero₂] at h3
  rw [hE, dim_riemannRoch_add_principal _ hw, dim_riemannRoch_zero] at h2
  obtain ⟨f, hf0, hf⟩ := (dim_riemannRoch_pos_iff ((p : ℤ) • (X0 - R) - D)).mp (by omega)
  have h4 : -((p : ℤ) • (X0 - R) - D) = dv k f :=
    eq_of_le_of_deg (fun V => hf V) (by rw [deg_neg, deg_principal_divisor_eq_zero₂]; omega)
  exact ⟨X0 - R, f, hf0, by rw [← h4]; abel⟩

theorem exists_eq_pow_smul_add_principal (p : ℕ) [Fact p.Prime]
    (h : ∀ D : Dv k M, deg D = 0 → ∃ (D1 : Dv k M) (f : M), f ≠ 0 ∧ D = (p : ℤ) • D1 + dv k f) (D : Dv k M)
    (hD : deg D = 0) : ∀ e : ℕ, ∃ (D1 : Dv k M) (f : M), f ≠ 0 ∧ D = (p : ℤ) ^ e • D1 + dv k f
  | 0 => ⟨D, 1, one_ne_zero, by rw [principalDivisor_one, pow_zero, one_smul, add_zero]⟩
  | e + 1 => by
    obtain ⟨D1, f, hf, h1⟩ := exists_eq_pow_smul_add_principal p h D hD e
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hd : deg D1 = 0 := by
      have h2 := congrArg deg h1
      rw [hD, deg_add, deg_smul, deg_principal_divisor_eq_zero₂, add_zero] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ hp0)
    obtain ⟨D2, g, hg, h2⟩ := h D1 hd
    refine ⟨D2, g ^ p ^ e * f, mul_ne_zero (pow_ne_zero _ hg) hf, ?_⟩
    rw [principalDivisor_mul₂ (pow_ne_zero _ hg) hf, principalDivisor_pow, h1, h2, smul_add, smul_smul, pow_succ, Nat.cast_pow, add_assoc]

theorem degree_zero_divisible_of_large_constants (p : ℕ) [Fact p.Prime] (h : Big_Cut) : DivisibilityStatement p := by
  intro k _ _ _ M _ _ _ _ _ e D hD
  obtain ⟨k', _, _, _, _, M', _, _, _, _, _, ι, act, h1, h2, h3, h4, h5⟩ := h k M
  obtain ⟨V0⟩ := exists_place (k := k) (F := M)
  obtain ⟨D1, f, hf, h6⟩ := exists_eq_pow_smul_add_principal p (exists_eq_smul_add_principal_of_deg_eq_zero p ⟨h1, h2, h3⟩ ⟨h4, h5⟩) (D - Finsupp.single V0 (deg D))
    (by rw [deg_sub, deg_single, sub_self]) e
  refine ⟨f, hf, fun V => ?_⟩
  have h7 := DFunLike.congr_fun h6 V
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply_eq_ord] at h7
  have h8 : (p : ℤ) ^ e ∣ Finsupp.single V0 (deg D) V := by
    by_cases hV : V = V0
    · rw [hV, Finsupp.single_eq_same]; exact hD
    · rw [Finsupp.single_eq_of_ne hV]; exact dvd_zero _
  have h9 : ord V f - D V = -((p : ℤ) ^ e * D1 V) - Finsupp.single V0 (deg D) V := by linarith
  rw [h9]
  exact dvd_sub (dvd_neg.mpr (dvd_mul_right _ _)) h8

end
end AbsoluteGrothendieck.CurveSurfaceGroup
