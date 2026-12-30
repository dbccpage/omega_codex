import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.PointDifferencesDivisible

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

theorem mem_divisibleModPrincipal_of_deg_eq_zero (p : ℕ) [Fact p.Prime] (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (hg : 0 < gen k' M')
    (E : Dv k' M') (hE : ∀ V : Place k M, E (pt_up H.ext V) = 0) (hd : deg E = 0) : E ∈ divisibleModPrincipal k' M' p := by
  classical
  obtain ⟨ψ, -⟩ := B.ex ∅
  have h1 : E = ∑ V ∈ E.support, E V • (Finsupp.single V (1 : ℤ) - Finsupp.single (embeddingPlace H.ext ψ) 1) := by
    have h2 : ∑ V ∈ E.support, E V = 0 := hd
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h2, zero_smul, sub_zero]
    simp only [Finsupp.smul_single_one]
    exact (Finsupp.sum_single E).symm
  rw [h1]
  refine sum_mem fun V hV => zsmul_mem ?_ _
  rcases place_eq_lift_or_embeddingPlace H.ext V with ⟨W, rfl⟩ | ⟨χ, rfl⟩
  · exact absurd (hE W) (Finsupp.mem_support_iff.mp hV)
  · exact point_sub_point_mem_divisibleModPrincipal p H B hg χ ψ

theorem embeddingDivisor_apply_lift (hι : IsConstExt k k' ι) {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) (V : Place k M) :
    embeddingDivisor (M' := M') hι φ (pt_up hι V) = 0 := by
  unfold embeddingDivisor
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (pt_ne_up hι _ V).symm

theorem lift_mem_divisibleModPrincipal (p : ℕ) [Fact p.Prime] (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (D : Dv k M) (hD : deg D = 0) :
    ex_up H.ext D ∈ divisibleModPrincipal k' M' p := by
  obtain ⟨φ, hφ⟩ := exists_isIndependentEmbeddings B (gen k' M')
  have hd0 : deg (ex_up H.ext D + embeddingDivisor H.ext φ) = gen k' M' := by
    rw [deg_add, ex_deg, hD, deg_embeddingDivisor, zero_add]
  obtain ⟨u, hu, hQ⟩ := exists_effective_of_deg_eq_genus hd0
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = ex_up H.ext D + embeddingDivisor H.ext φ + dv k' u := ⟨_, rfl⟩
  have hd : deg Q = gen k' M' := by rw [hQe, deg_add, hd0, deg_principal_divisor_eq_zero₂, add_zero]
  rw [← hQe] at hQ
  have hu' : ∀ τ : k' ≃ₐ[k] k', act τ u ≠ 0 := fun τ => (map_ne_zero _).mpr hu
  have cnt := false_of_stabiliser_fixes_point p H B φ hφ Q hQ hd fun τ hτ => ⟨(u / act τ u) ^ p, pow_ne_zero _ (div_ne_zero hu (hu' τ)), by
    rw [principalDivisor_pow, principalDivisor_div hu (hu' τ)]
    congr 1
    rw [hQe, constantActDivisor_add, constantActDivisor_add, constantActDivisor_lift H, divisorAction_principalDivisor H, add_assoc, add_assoc, add_right_inj] at hτ
    rw [eq_sub_of_add_eq hτ]
    abel⟩
  have hold : ∀ V : Place k M, Q (pt_up H.ext V) = 0 := fun V => by
    by_contra hW
    exact cnt _ hW fun τ _ => P_up H τ V
  have h1 : Q - embeddingDivisor H.ext φ ∈ divisibleModPrincipal k' M' p := by
    rcases Nat.eq_zero_or_pos (gen k' M') with h0 | h0
    · have e1 : (0 : Dv k' M') = Q := eq_of_le_of_deg hQ (by rw [hd, deg_zero]; omega)
      have e2 : (0 : Dv k' M') = embeddingDivisor H.ext φ :=
        eq_of_le_of_deg (embeddingDivisor_nonneg H.ext φ) (by rw [deg_embeddingDivisor, deg_zero]; omega)
      rw [← e1, ← e2, sub_zero]
      exact zero_mem _
    · refine mem_divisibleModPrincipal_of_deg_eq_zero p H B h0 _ (fun V => ?_) (by rw [deg_sub, hd, deg_embeddingDivisor, sub_self])
      rw [Finsupp.sub_apply, hold, embeddingDivisor_apply_lift, sub_zero]
  have h2 : dv k' u ∈ divisibleModPrincipal k' M' p := ⟨0, u, hu, by rw [smul_zero, zero_add]⟩
  have h3 : ex_up H.ext D = Q - embeddingDivisor H.ext φ - dv k' u := by rw [hQe]; abel
  rw [h3]
  exact sub_mem h1 h2

theorem exists_places_lowering_dimension (hι : IsConstExt k k' ι) (E : Dv k' M') : ∀ j : ℕ, ∃ R : Dv k M, deg R = j ∧
    dm k' (LL (E - ex_up hι R)) ≤ dm k' (LL E) - j
  | 0 => ⟨0, deg_zero, by rw [ex_up, Finsupp.mapDomain_zero, sub_zero]; omega⟩
  | j + 1 => by
    obtain ⟨R, hR, hm⟩ := exists_places_lowering_dimension hι E j
    have step : ∀ V : Place k M, E - ex_up hι (R + Finsupp.single V 1) =
        E - ex_up hι R - Finsupp.single (pt_up hι V) 1 := fun V => by
      rw [ex_add, sub_add_eq_sub_sub, ex_up, ex_up, Finsupp.mapDomain_single]
    have hdeg : ∀ V : Place k M, deg (R + Finsupp.single V 1) = ((j + 1 : ℕ) : ℤ) := fun V => by
      rw [deg_add, hR, deg_single]; push_cast; ring
    generalize E - ex_up hι R = E1 at step hm
    rcases Nat.eq_zero_or_pos (dm k' (LL E1)) with h0 | h0
    · obtain ⟨V⟩ := exists_place (k := k) (F := M)
      have h1 := dim_riemannRoch_mono (divisor_sub_single_le E1 (pt_up hι V))
      exact ⟨_, hdeg V, by rw [step]; omega⟩
    · obtain ⟨f, hf0, hf⟩ := (dim_riemannRoch_pos_iff E1).mp h0
      have := infinite_places (k := k) (F := M)
      have hfin : ((pt_up hι) ⁻¹' ((dv k' f + E1).support : Set (Place k' M'))).Finite :=
        (Finset.finite_toSet _).preimage (ex_up_inj hι).injOn
      obtain ⟨V, hV⟩ := hfin.exists_notMem
      have hV0 : ord (pt_up hι V) f + E1 (pt_up hι V) = 0 := Finsupp.notMem_support_iff.mp hV
      refine ⟨_, hdeg V, ?_⟩
      rw [step]
      have := riemannRochSpace_finiteDimensional E1
      have hlt : RiemannRochSubspace₄ (E1 - Finsupp.single (pt_up hι V) 1) < RiemannRochSubspace₄ E1 := by
        refine lt_of_le_of_ne (riemannRochSpace_mono₁₁ (divisor_sub_single_le _ _)) fun he => ?_
        have h2 : f ∈ RiemannRochSubspace₄ E1 := (mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr hf)
        rw [← he, mem_riemannRochSpace_iff₆] at h2
        have h3 := h2.resolve_left hf0 (pt_up hι V)
        rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h3
        omega
      have h4 := Submodule.finrank_lt_finrank_of_lt hlt
      rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace] at h4
      omega

end
end AbsoluteGrothendieck.CurveSurfaceGroup
