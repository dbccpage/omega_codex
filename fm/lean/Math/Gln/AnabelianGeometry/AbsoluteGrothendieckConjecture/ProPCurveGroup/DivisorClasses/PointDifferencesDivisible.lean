import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.FiniteOrbits

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

variable (k' M') in
def divisibleModPrincipal (p : ℕ) : AddSubgroup (Dv k' M') where
  carrier := {A | ∃ (A' : Dv k' M') (u : M'), u ≠ 0 ∧ A = (p : ℤ) • A' + dv k' u}
  zero_mem' := ⟨0, 1, one_ne_zero, by rw [principalDivisor_one, smul_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨A, u, hu, rfl⟩ ⟨A', u', hu', rfl⟩
    exact ⟨A + A', u * u', mul_ne_zero hu hu', by rw [principalDivisor_mul₂ hu hu', smul_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨A, u, hu, rfl⟩
    exact ⟨-A, 1 / u, div_ne_zero one_ne_zero hu, by
      rw [principalDivisor_div one_ne_zero hu, principalDivisor_one, smul_neg]; abel⟩

theorem constantActDivisor_mem_divisibleModPrincipal (p : ℕ) (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {A : Dv k' M'} (h : A ∈ divisibleModPrincipal k' M' p) :
    constantActDivisor act σ A ∈ divisibleModPrincipal k' M' p := by
  obtain ⟨A', u, hu, rfl⟩ := h
  exact ⟨constantActDivisor act σ A', act σ u, (map_ne_zero _).mpr hu, by rw [constantActDivisor_add, constantActDivisor_smul H, divisorAction_principalDivisor H]⟩

theorem P_to (H : isConstantExtensionAction ι act) {σ : k' ≃ₐ[k] k'} {χ ω : M →ₐ[k] k'} (h : ∀ a : M, σ (χ a) = ω a) :
    constantActPlace act σ (embeddingPlace H.ext χ) = embeddingPlace H.ext ω := by
  rw [P_pt H]
  congr 1
  exact AlgHom.ext h

theorem point_sub_point_mem_divisibleModPrincipal (p : ℕ) [Fact p.Prime] (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (hg : 0 < gen k' M')
    (φ1 φ2 : M →ₐ[k] k') :
    Finsupp.single (embeddingPlace H.ext φ1) (1 : ℤ) - Finsupp.single (embeddingPlace H.ext φ2) 1 ∈ divisibleModPrincipal k' M' p := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isIndependentEmbeddings B (gen k' M')
  obtain ⟨V0⟩ := exists_place (k := k) (F := M)
  have hd0 : deg ((p : ℤ) • embeddingDivisor H.ext φ - Finsupp.single (pt_up H.ext V0) (((p : ℤ) - 1) * gen k' M')) =
      gen k' M' := by
    rw [deg_sub, deg_smul, deg_embeddingDivisor, deg_single]; ring
  obtain ⟨u, hu, hQ⟩ := exists_effective_of_deg_eq_genus hd0
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = (p : ℤ) • embeddingDivisor H.ext φ -
    Finsupp.single (pt_up H.ext V0) (((p : ℤ) - 1) * gen k' M') + dv k' u := ⟨_, rfl⟩
  have hd : deg Q = gen k' M' := by rw [hQe, deg_add, hd0, deg_principal_divisor_eq_zero₂, add_zero]
  rw [← hQe] at hQ
  have hu' : ∀ τ : k' ≃ₐ[k] k', act τ u ≠ 0 := fun τ => (map_ne_zero _).mpr hu
  have key : ∀ τ : k' ≃ₐ[k] k', constantActDivisor act τ Q - Q =
      (p : ℤ) • (constantActDivisor act τ (embeddingDivisor H.ext φ) - embeddingDivisor H.ext φ) + dv k' (act τ u / u) := fun τ => by
    rw [hQe, constantActDivisor_add, constantActDivisor_sub H, constantActDivisor_smul H, constantActDivisor_single, P_up H, divisorAction_principalDivisor H, principalDivisor_div (hu' τ) hu, smul_sub]
    abel
  have cnt := false_of_stabiliser_fixes_point p H B φ hφ Q hQ hd fun τ hτ => ⟨u / act τ u, div_ne_zero hu (hu' τ), by
    have h1 := key τ
    rw [hτ, sub_self, principalDivisor_div (hu' τ) hu] at h1
    rw [principalDivisor_div hu (hu' τ), eq_neg_of_add_eq_zero_left h1.symm]
    abel⟩
  obtain ⟨W, hW⟩ : ∃ W, Q W ≠ 0 := by
    by_contra hn
    push Not at hn
    have h0 : Q = 0 := Finsupp.ext hn
    rw [h0, deg_zero] at hd
    omega
  rcases place_eq_lift_or_embeddingPlace H.ext W with ⟨V, rfl⟩ | ⟨χ, rfl⟩
  · exact (cnt _ hW fun τ _ => P_up H τ V).elim
  have hχ : Transcendental (IntermediateField.adjoin k (coordinateValuesOfDivisor H.ext (Q - Finsupp.single (embeddingPlace H.ext χ) 1) : Set k')) (χ (algebraMap (RatFunc k) M RatFunc.X)) :=
    fun ha => cnt _ hW fun τ hτ => constantActPlace_embeddingPlace_of_fixes H (Fix_alg hτ ha) χ rfl
  obtain ⟨ω, hω⟩ := B.ex (coordinateValuesOfDivisor H.ext (Q - Finsupp.single (embeddingPlace H.ext χ) 1) ∪ {χ (algebraMap (RatFunc k) M RatFunc.X), φ1 (algebraMap (RatFunc k) M RatFunc.X), φ2 (algebraMap (RatFunc k) M RatFunc.X)})
  obtain ⟨τ, hτ, hτχ⟩ := B.tr _ χ ω hχ fun ha => hω (isAlgebraic_adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha)
  have h1 : Finsupp.single (embeddingPlace H.ext ω) (1 : ℤ) - Finsupp.single (embeddingPlace H.ext χ) 1 ∈ divisibleModPrincipal k' M' p := by
    have h3 := divisor_action_eq_self_of_coordinateValues_subset H hτ _ subset_rfl
    rw [constantActDivisor_sub H, constantActDivisor_single, P_to H hτχ] at h3
    refine ⟨_, _, div_ne_zero (hu' τ) hu, Eq.trans ?_ (key τ)⟩
    rw [sub_eq_iff_eq_add.mp h3]
    abel
  have h2 : ∀ ψ : M →ₐ[k] k', ψ (algebraMap (RatFunc k) M RatFunc.X) ∈ ({χ (algebraMap (RatFunc k) M RatFunc.X), φ1 (algebraMap (RatFunc k) M RatFunc.X), φ2 (algebraMap (RatFunc k) M RatFunc.X)} : Finset k') →
      Transcendental (IntermediateField.adjoin k (({ω (algebraMap (RatFunc k) M RatFunc.X)} : Finset k') : Set k')) (ψ (algebraMap (RatFunc k) M RatFunc.X)) := fun ψ hψ =>
    transcendental_exchange ψ fun ha => hω (isAlgebraic_adjoin_mono (Set.singleton_subset_iff.mpr
      (Finset.mem_coe.mpr (Finset.mem_union_right _ hψ))) ha)
  have h4 : ∀ ψ : M →ₐ[k] k', ψ (algebraMap (RatFunc k) M RatFunc.X) ∈ ({χ (algebraMap (RatFunc k) M RatFunc.X), φ1 (algebraMap (RatFunc k) M RatFunc.X), φ2 (algebraMap (RatFunc k) M RatFunc.X)} : Finset k') →
      Finsupp.single (embeddingPlace H.ext ω) (1 : ℤ) - Finsupp.single (embeddingPlace H.ext ψ) 1 ∈ divisibleModPrincipal k' M' p := fun ψ hψ => by
    obtain ⟨σ, hσ, hσχ⟩ := B.tr _ χ ψ (h2 χ (by simp)) (h2 ψ hψ)
    have h5 := constantActDivisor_mem_divisibleModPrincipal p H σ h1
    rwa [constantActDivisor_sub H, constantActDivisor_single, constantActDivisor_single, P_to H hσχ, constantActPlace_embeddingPlace_of_fixes H hσ ω (by simp)] at h5
  have h6 := sub_mem (h4 φ2 (by simp)) (h4 φ1 (by simp))
  rwa [sub_sub_sub_cancel_left] at h6

end
end AbsoluteGrothendieck.CurveSurfaceGroup
