import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.PointOrbits

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

theorem divisor_sub_single_le (E : Dv k' M') (P : Place k' M') : E - Finsupp.single P 1 ≤ E := fun V => by
  classical
  have h0 : 0 ≤ (Finsupp.single P (1 : ℤ)) V := by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  simp only [Finsupp.coe_sub, Pi.sub_apply]
  omega

theorem dim_sub_generic_point_add_one (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (T : Finset k') (E : Dv k' M')
    (hE : ∀ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (T : Set k') τ → constantActDivisor act τ E = E) (ψ : M →ₐ[k] k')
    (hψ : Transcendental (IntermediateField.adjoin k (T : Set k')) (ψ (algebraMap (RatFunc k) M RatFunc.X)))
    (hpos : 0 < dm k' (LL E)) :
    dm k' (LL (E - Finsupp.single (embeddingPlace H.ext ψ) 1)) + 1 = dm k' (LL E) := by
  set P := embeddingPlace H.ext ψ
  set E' := E - Finsupp.single P 1
  have hstep := dim_riemannRoch_add_single_le E' P
  rw [show E' + Finsupp.single P 1 = E by simp [E']] at hstep
  have hle : RiemannRochSubspace₄ E' ≤ RiemannRochSubspace₄ E := riemannRochSpace_mono₁₁ (divisor_sub_single_le E P)
  have hne : dm k' (LL E') ≠ dm k' (LL E) := by
    intro heq
    have hEq : RiemannRochSubspace₄ E' = RiemannRochSubspace₄ E := by
      have := riemannRochSpace_finiteDimensional E
      exact Submodule.eq_of_le_of_finrank_eq hle heq
    obtain ⟨f, hf0, hf⟩ := (dim_riemannRoch_pos_iff E).mp hpos
    have hall : ∀ g ∈ LL E, g ∈ LL E' := fun g hg => by
      have h1 : g ∈ RiemannRochSubspace₄ E := Submodule.subset_span hg
      rw [← hEq] at h1
      exact (mem_riemannRochSpace_iff₆ E' g).mp h1
    apply hψ
    refine isAlgebraic_of_finite_place_orbit H B T ψ (Function.support (fun V => ord V f + E V))
      (((ord_finite f).union E.finite_support).subset (Function.support_add _ _)) fun τ hτ => ?_
    have hg : act τ⁻¹ f ∈ LL E := by
      have h1 := act_mem_riemannRochSpace H τ⁻¹ (show f ∈ LL E from Or.inr hf)
      rwa [hE τ⁻¹ (fixesAlgebraicOver_inv hτ)] at h1
    have h2 := act_mem_riemannRochSpace H τ (hall _ hg)
    rw [constantAction_apply_inv_apply, constantActDivisor_sub H, hE τ hτ, constantActDivisor_single] at h2
    rcases h2 with h0 | h1
    · exact absurd h0 hf0
    · have h3 := h1 (constantActPlace act τ P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h3
      show ord (constantActPlace act τ P) f + E (constantActPlace act τ P) ≠ 0
      omega
  have hm : dm k' (LL E') ≤ dm k' (LL E) := dim_riemannRoch_mono (divisor_sub_single_le E P)
  omega

end
end AbsoluteGrothendieck.CurveSurfaceGroup
