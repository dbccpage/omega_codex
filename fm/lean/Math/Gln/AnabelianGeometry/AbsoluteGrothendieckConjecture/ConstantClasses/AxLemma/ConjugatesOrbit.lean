import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.AxLemma₂
open Polynomial
noncomputable section

variable {K Γ : Type} [Field K] [Group Γ] [MulSemiringAction Γ K]

theorem aeval_smul_fixedPoints (σ : Γ) (y : K) (q : (FixedPoints.subfield Γ K)[X]) : aeval (σ • y) q = σ • aeval y q := by
  have h := Polynomial.hom_eval₂ q (algebraMap (FixedPoints.subfield Γ K) K)
    (MulSemiringAction.toRingHom Γ K σ) y
  have hc : (MulSemiringAction.toRingHom Γ K σ).comp (algebraMap (FixedPoints.subfield Γ K) K) =
      algebraMap (FixedPoints.subfield Γ K) K := by
    ext a
    exact a.2 σ
  rw [hc] at h
  rw [aeval_def, aeval_def]
  exact h.symm

theorem exists_smul_eq_of_root_minpoly {y : K} (hy : IsAlgebraic (FixedPoints.subfield Γ K) y) (r : K)
    (hr : aeval r (minpoly (FixedPoints.subfield Γ K) y) = 0) : ∃ σ : Γ, σ • y = r := by
  classical
  have hyi := hy.isIntegral
  have hfin : (MulAction.orbit Γ y).Finite := by
    refine (Polynomial.rootSet_finite (minpoly (FixedPoints.subfield Γ K) y) K).subset ?_
    rintro _ ⟨σ, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hyi, ?_⟩
    show aeval (σ • y) _ = 0
    rw [aeval_smul_fixedPoints, minpoly.aeval, smul_zero]
  let Q : K[X] := ∏ z ∈ hfin.toFinset, (X - C z)
  have hQ : ∀ σ : Γ, Q.map (MulSemiringAction.toRingHom Γ K σ) = Q := by
    intro σ
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply]
    refine Finset.prod_equiv (MulAction.toPerm σ) (fun z => ?_) (fun z _ => rfl)
    simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨σ * τ, mul_smul σ τ y⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨σ⁻¹ * τ, ?_⟩
      have hτ' : τ • y = σ • z := hτ
      show (σ⁻¹ * τ) • y = z
      rw [mul_smul, hτ', inv_smul_smul]
  have hl : Q ∈ Polynomial.lifts (algebraMap (FixedPoints.subfield Γ K) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨Q.coeff n, fun σ => ?_⟩, rfl⟩
    have h := congrArg (fun q => q.coeff n) (hQ σ)
    simpa [coeff_map] using h
  obtain ⟨Q', hQ'⟩ := (Polynomial.mem_lifts _).mp hl
  have hev : ∀ t : K, aeval t Q' = ∏ z ∈ hfin.toFinset, (t - z) := by
    intro t
    rw [aeval_def, ← eval_map, hQ']
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
  have h0 : aeval y Q' = 0 := by
    rw [hev]
    exact Finset.prod_eq_zero (i := y) (hfin.mem_toFinset.mpr (MulAction.mem_orbit_self y)) (sub_self y)
  obtain ⟨u, hu⟩ := minpoly.dvd _ y h0
  have h1 : aeval r Q' = 0 := by rw [hu, map_mul, hr, zero_mul]
  rw [hev, Finset.prod_eq_zero_iff] at h1
  obtain ⟨z, hz, h2⟩ := h1
  obtain ⟨σ, hσ⟩ := hfin.mem_toFinset.mp hz
  exact ⟨σ, hσ.trans (sub_eq_zero.mp h2).symm⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.AxLemma₂
