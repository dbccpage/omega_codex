import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.NonEigenvectorsOpen

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem exists_level_norm_annihilating_forms (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) (z : Lat p (Fin h))
    (hz : Prim p z) (hne : ¬ Eig p (One p 2 L) z) :
    ∃ κ : ℕ, ∀ z' ∈ cell p (κ + 1) z, Prim p z' ∧ ¬ Eig p (One p 2 L) z' ∧
      ∀ j : ℕ, ¬ Eig p (One p 2 L ^ (p ^ j)) z' ∧
        ∃ Lj : Module.End ℤ_[p] (Lat p (Fin h)),
          One p 2 L ^ (p ^ j) = One p (j + 2) Lj ∧
          (∃ q : Polynomial ℤ_[p], Lj = L + (p : ℤ_[p]) • Polynomial.aeval L q) ∧
          (∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 → ‖l (Lj z')‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) ∧
          ∃ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 ∧ ‖l (Lj z')‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
  obtain ⟨i0, hi0⟩ := hz
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpZ : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨U, hU⟩ := PadicInt.isUnit_iff.mpr hi0
  have hUn : ‖((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (Units.isUnit _)
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], c = ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * L z i0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Lat p (Fin h), v = (z i0) • L z - (L z i0) • z := ⟨_, rfl⟩
  have hvi0 : v i0 = 0 := by
    rw [hv, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have hUU : ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (U : ℤ_[p]) = 1 := Units.inv_mul U
  have hLz : L z = c • z + ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • v := by
    rw [hc, hv, ← hU, smul_sub, smul_smul, hUU, one_smul, smul_smul]
    abel
  have hv0 : v ≠ 0 := by
    intro h0
    apply hne
    refine ⟨1 + (p : ℤ_[p]) ^ 2 * c, ?_⟩
    rw [One, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hLz, h0]
    module
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) ⟨i0, Finset.mem_univ _⟩
  have hvi1 : v i1 ≠ 0 := by
    intro h1
    apply hv0
    funext i
    have := hi1 i (Finset.mem_univ _)
    rw [h1, norm_zero] at this
    exact norm_le_zero_iff.mp this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = (v i1).valuation := ⟨_, rfl⟩
  have hnv1 : ‖v i1‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
    rw [hκ]; exact PadicInt.norm_eq_zpow_neg_valuation hvi1
  have hdiv : ∀ i, ∃ y : ℤ_[p], v i = (p : ℤ_[p]) ^ κ * y := by
    intro i
    have : ‖v i‖ ≤ (p : ℝ) ^ (-(κ : ℤ)) := hnv1 ▸ hi1 i (Finset.mem_univ _)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp this)
    exact ⟨y, by rw [← hy, mul_comm]⟩
  choose v' hv' using hdiv
  have hvv : v = ((p : ℤ_[p]) ^ κ) • v' := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hv' i]
  have hv'0 : v' i0 = 0 := by
    have := hv' i0
    rw [hvi0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hpZ)
  have hv'1 : ‖v' i1‖ = 1 := by
    have h2 := hnv1
    rw [hv' i1, norm_mul, PadicInt.norm_p_pow] at h2
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(κ : ℤ)) := by positivity
    nlinarith [h2]
  have hLz' : L z = c • z + ((p : ℤ_[p]) ^ κ) • (((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • v') := by
    rw [hLz, hvv, smul_comm ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p])]
  refine ⟨κ, fun z' hz' => ?_⟩
  have hdiff : ∀ i, ∃ y : ℤ_[p], z' i - z i = (p : ℤ_[p]) ^ (κ + 1) * y := by
    intro i
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp (hz' i))
    exact ⟨y, by rw [← hy, mul_comm]⟩
  choose e he using hdiff
  have hze : z' = z + ((p : ℤ_[p]) ^ (κ + 1)) • e := funext fun i => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← he i]; ring
  have hz'i0 : ‖z' i0‖ = 1 := by
    have h1 : ‖z' i0 - z i0‖ < 1 :=
      lt_of_le_of_lt (hz' i0) (zpow_lt_one_of_neg₀ hp1 (by omega))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z i0) (y := z' i0 - z i0)
      (by rw [hi0]; exact h1.ne')
    rw [add_sub_cancel, hi0, max_eq_left h1.le] at this
    exact this
  let ls : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p] :=
    (z' i0) • (LinearMap.proj i1 : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p]) -
      (z' i1) • (LinearMap.proj i0 : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p])
  have hls : ∀ y, ls y = z' i0 * y i1 - z' i1 * y i0 := fun y => rfl
  have hlsz : ls z' = 0 := by rw [hls]; ring
  have hlsv : ‖((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ls v'‖ = 1 := by
    rw [hls, hv'0, mul_zero, sub_zero, norm_mul, norm_mul, hUn, hz'i0, hv'1, one_mul, one_mul]
  have main : ∀ j : ℕ, ¬ Eig p (One p 2 L ^ (p ^ j)) z' ∧
      ∃ Lj : Module.End ℤ_[p] (Lat p (Fin h)),
        One p 2 L ^ (p ^ j) = One p (j + 2) Lj ∧
        (∃ q : Polynomial ℤ_[p], Lj = L + (p : ℤ_[p]) • Polynomial.aeval L q) ∧
        (∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 → ‖l (Lj z')‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) ∧
        ∃ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 ∧ ‖l (Lj z')‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
    intro j
    obtain ⟨q, hq⟩ := op_pow p L j
    obtain ⟨cQ, wQ, hQ⟩ := sub_alg p L z (((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • v') c κ hLz' q
    obtain ⟨Lj, hLj⟩ : ∃ Lj : Module.End ℤ_[p] (Lat p (Fin h)),
        Lj = L + (p : ℤ_[p]) • aeval L q := ⟨_, rfl⟩
    have h1 : Lj z = L z + (p : ℤ_[p]) • aeval L q z := by rw [hLj]; rfl
    have key : Lj z' = ((p : ℤ_[p]) ^ κ) • (((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • v') +
        (c + (p : ℤ_[p]) * cQ) • z' +
        ((p : ℤ_[p]) ^ (κ + 1)) • (wQ + Lj e - (c + (p : ℤ_[p]) * cQ) • e) := by
      rw [hze, map_add, map_smul, h1, hLz', hQ]
      module
    have hform : ∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 →
        l (Lj z') = (p : ℤ_[p]) ^ κ * (((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * l v') +
          (p : ℤ_[p]) ^ (κ + 1) * l (wQ + Lj e - (c + (p : ℤ_[p]) * cQ) • e) := by
      intro l hl
      rw [key, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hl, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    have hlsL : ‖ls (Lj z')‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
      rw [hform ls hlsz]; exact norm_two_eq p κ _ _ hlsv
    refine ⟨?_, Lj, hLj ▸ hq, ⟨q, hLj⟩, fun l hl => ?_, ls, hlsz, hlsL⟩
    · rintro ⟨u, hu⟩
      rw [hq, ← hLj, One, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply] at hu
      have := congrArg ls hu
      rw [map_add, map_smul, map_smul, hlsz, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at this
      have h0 : ls (Lj z') = 0 :=
        (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hpZ)
      rw [h0, norm_zero] at hlsL
      have : (0 : ℝ) < (p : ℝ) ^ (-(κ : ℤ)) := by positivity
      linarith
    · rw [hform l hl]; exact norm_two_le p κ _ _
  refine ⟨⟨i0, hz'i0⟩, ?_, main⟩
  have := (main 0).1
  simpa only [pow_zero, pow_one] using this

theorem nonEigenvectorNeighborhoodBound_holds : NonEigenvectorNeighborhoodBound p := ⟨fun h L z hz hne => exists_level_norm_annihilating_forms p h L z hz hne, open_ne p⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
