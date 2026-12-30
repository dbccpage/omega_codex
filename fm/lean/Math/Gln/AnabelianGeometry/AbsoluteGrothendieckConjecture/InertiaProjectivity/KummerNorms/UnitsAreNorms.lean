import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.KummerNorms.UnitApproximation

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H : Subgroup (padicInertiaSubgroup p)} {ζ π α : PadicAlgebraicClosure p}

theorem principal_unit_norm_approximation (hRES : ResidueRepresentativesPDivisible p) (hζ : IsPrimitiveRoot ζ p) (hU : Unif p H π)
    (hα : α ^ p = π) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) {i : ℕ} (hi1 : 1 ≤ i) (hxn : ‖x‖ = ‖π‖ ^ i)
    (norms_le_uniformBound : ‖ζ - 1‖ ^ p < ‖π‖ ^ i) :
    ∃ m x', Nrm p H ζ α m ∧ x' ∈ InertiaFixedElements₂ p H ∧ ‖x'‖ < ‖π‖ ^ i ∧ 1 + x = m * (1 + x') := by
  have hap : ∃ m, Nrm p H ζ α m ∧ m ∈ InertiaFixedElements₂ p H ∧ ‖m‖ = 1 ∧ ‖1 + x - m‖ < ‖π‖ ^ i := by
    by_cases hpi : p ∣ i
    · obtain ⟨k, rfl⟩ := hpi
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h
          simp at hi1
        · exact h
      exact exists_kummerNorm_approx_of_prime_mul p hRES hζ hU hα hx hk hxn norms_le_uniformBound
    · exact exists_kummerNorm_approx_of_not_dvd p hRES hζ hU hα hx hpi hxn
  obtain ⟨m, hm, hmK, hmn, hlt⟩ := hap
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, norm_zero] at hmn
    exact zero_ne_one hmn
  refine ⟨m, (1 + x - m) / m, hm, ?_, ?_, ?_⟩
  · exact (mem_inertiaFixedField_iff p).1 (div_mem (sub_mem (add_mem (one_mem _) hx) hmK) hmK)
  · rwa [norm_div, hmn, div_one]
  · field_simp
    ring

theorem principalUnit_isNorm_kummer (hRES : ResidueRepresentativesPDivisible p) (hrationalClassRoot : RootStatement₂ p) (hζ : IsPrimitiveRoot ζ p)
    (hζK : ζ ∈ InertiaFixedElements₂ p H) (hU : Unif p H π) (hα : α ^ p = π) {N : ℕ}
    (hN : ‖π‖ ^ N ≤ ‖ζ - 1‖ ^ p) :
    ∀ n i : ℕ, 1 ≤ i → N ≤ i + n → ∀ x ∈ InertiaFixedElements₂ p H, ‖x‖ ≤ ‖π‖ ^ i → Nrm p H ζ α (1 + x) := by
  have hroot : ∀ x ∈ InertiaFixedElements₂ p H, ‖x‖ ≤ ‖ζ - 1‖ ^ p → Nrm p H ζ α (1 + x) := by
    intro x hx h
    obtain ⟨β, hβ, hβp⟩ := hrationalClassRoot hRES H ζ x hζ hζK hx h
    rw [← hβp]
    exact kummerNorm_pow_prime p hβ
  intro n
  induction n with
  | zero =>
    intro i _ hNi x hx hxi
    refine hroot x hx (hxi.trans ((pow_le_pow_of_le_one (norm_nonneg _) hU.2.2.1.le ?_).trans hN))
    omega
  | succ n ih =>
    intro i hi hNi x hx hxi
    by_cases hr : ‖x‖ ≤ ‖ζ - 1‖ ^ p
    · exact hroot x hx hr
    by_cases hlt : ‖x‖ < ‖π‖ ^ i
    · exact ih (i + 1) (by omega) (by omega) x hx (norm_le_uniformizer_pow_succ_of_lt p hU hx hlt)
    have hxn : ‖x‖ = ‖π‖ ^ i := le_antisymm hxi (not_lt.1 hlt)
    obtain ⟨m, x', hm, hx', hx'n, he⟩ :=
      principal_unit_norm_approximation p hRES hζ hU hα hx hi hxn (hxn ▸ not_le.1 hr)
    rw [he]
    exact kummerNorm_mul p hm (ih (i + 1) (by omega) (by omega) x' hx' (norm_le_uniformizer_pow_succ_of_lt p hU hx' hx'n))

theorem kummerNorm_one_add_of_norm_lt_one (hRES : ResidueRepresentativesPDivisible p) (hrationalClassRoot : RootStatement₂ p) (hζ : IsPrimitiveRoot ζ p)
    (hζK : ζ ∈ InertiaFixedElements₂ p H) (hU : Unif p H π) (hα : α ^ p = π) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H)
    (hx1 : ‖x‖ < 1) : Nrm p H ζ α (1 + x) := by
  have hp : p.Prime := Fact.out
  have hz : 0 < ‖ζ - 1‖ ^ p :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hζ.ne_one hp.one_lt))) _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hz hU.2.2.1
  have h1 : ‖x‖ ≤ ‖π‖ ^ (0 + 1) := norm_le_uniformizer_pow_succ_of_lt p hU hx (by rwa [pow_zero])
  exact principalUnit_isNorm_kummer p hRES hrationalClassRoot hζ hζK hU hα hN.le N 1 le_rfl (by omega) x hx h1

theorem kummerNorm_of_norm_eq_one (hRES : ResidueRepresentativesPDivisible p) (hrationalClassRoot : RootStatement₂ p) (hζ : IsPrimitiveRoot ζ p)
    (hζK : ζ ∈ InertiaFixedElements₂ p H) (hU : Unif p H π) (hα : α ^ p = π) {u : PadicAlgebraicClosure p} (hu : u ∈ InertiaFixedElements₂ p H)
    (hun : ‖u‖ = 1) : Nrm p H ζ α u := by
  obtain ⟨z, hzU, hz⟩ := hRES.1 u hun
  obtain ⟨w, hwU, hwz⟩ := hRES.2 z hzU
  have hzn : ‖z‖ = 1 := norm_eq_one_of_mem_primeToPRootsOfUnity p hzU
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hzn
    exact zero_ne_one hzn
  have hzK : z ∈ inertiaSubgroupFixedField p H := mem_fixed_field_of_mem_primeToPRootsOfUnity p H hzU
  have e : u = z * (1 + (u / z - 1)) := by
    field_simp
    ring
  have e2 : u / z - 1 = (u - z) / z := by
    field_simp
  rw [e]
  refine kummerNorm_mul p (hwz ▸ kummerNorm_pow_prime p (mem_fixed_field_of_mem_primeToPRootsOfUnity p H hwU)) ?_
  refine kummerNorm_one_add_of_norm_lt_one p hRES hrationalClassRoot hζ hζK hU hα ?_ ?_
  · exact (mem_inertiaFixedField_iff p).1 (sub_mem (div_mem hu hzK) (one_mem _))
  · rwa [e2, norm_div, hzn, div_one]

theorem kummerNorm_uniformizer (hRES : ResidueRepresentativesPDivisible p) (hrationalClassRoot : RootStatement₂ p) (hζ : IsPrimitiveRoot ζ p)
    (hζK : ζ ∈ InertiaFixedElements₂ p H) (hU : Unif p H π) (hα : α ^ p = π) : Nrm p H ζ α π := by
  set c := ∏ j ∈ Finset.range p, ζ ^ j with hc_def
  have hζK' : ζ ∈ inertiaSubgroupFixedField p H := hζK
  have hcK : c ∈ inertiaSubgroupFixedField p H := prod_mem fun j _ => pow_mem hζK' j
  have hcn : ‖c‖ = 1 := by
    rw [hc_def, norm_prod]
    exact Finset.prod_eq_one fun j _ => by rw [norm_pow, norm_eq_one_of_isPrimitiveRoot_prime p hζ, one_pow]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact zero_ne_one hcn
  have e : ∏ j ∈ Finset.range p, (ζ ^ j * α) = c * π := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hα]
  have e2 : π = c⁻¹ * ∏ j ∈ Finset.range p, (ζ ^ j * α) := by
    rw [e]
    field_simp
  rw [e2]
  refine kummerNorm_mul p (kummerNorm_of_norm_eq_one p hRES hrationalClassRoot hζ hζK hU hα (inv_mem hcK) ?_) (nrm_X p)
  rw [norm_inv, hcn, inv_one]

theorem nrm_zpow (hRES : ResidueRepresentativesPDivisible p) (hrationalClassRoot : RootStatement₂ p) (hζ : IsPrimitiveRoot ζ p)
    (hζK : ζ ∈ InertiaFixedElements₂ p H) (hU : Unif p H π) (hα : α ^ p = π) (n : ℤ) : Nrm p H ζ α (π ^ n) := by
  have hp : p.Prime := Fact.out
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hU.2.1
  have hπK : π ∈ inertiaSubgroupFixedField p H := hU.1
  have hnat : ∀ r : ℕ, Nrm p H ζ α (π ^ r) := by
    intro r
    induction r with
    | zero => simpa using kummerNorm_one p
    | succ r ih =>
      rw [pow_succ]
      exact kummerNorm_mul p ih (kummerNorm_uniformizer p hRES hrationalClassRoot hζ hζK hU hα)
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ hpz.ne'
  have e : π ^ n = (π ^ (n / (p : ℤ))) ^ p * π ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (π ^ (n / (p : ℤ))), ← zpow_mul, ← zpow_natCast π, Int.toNat_of_nonneg hr,
      ← zpow_add₀ hπ0, Int.ediv_mul_add_emod]
  rw [e]
  exact kummerNorm_mul p (kummerNorm_pow_prime p (zpow_mem hπK _)) (hnat _)

theorem units_are_norms : UnitsAreNorms p := by
  intro hRES hrationalClassRoot H ζ π α b hζ hζK hU hα hb hb0
  obtain ⟨n, hn⟩ := hU.2.2.2 b hb hb0
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hU.2.1
  have hπK : π ∈ inertiaSubgroupFixedField p H := hU.1
  have hbK : b ∈ inertiaSubgroupFixedField p H := hb
  have hπn : π ^ n ≠ 0 := zpow_ne_zero n hπ0
  have hπnn : ‖π‖ ^ n ≠ 0 := zpow_ne_zero n (norm_ne_zero_iff.2 hπ0)
  have e : b = (b / π ^ n) * π ^ n := by
    field_simp
  rw [e]
  refine kummerNorm_mul p (kummerNorm_of_norm_eq_one p hRES hrationalClassRoot hζ hζK hU hα (div_mem hbK (zpow_mem hπK n)) ?_)
    (nrm_zpow p hRES hrationalClassRoot hζ hζK hU hα n)
  rw [norm_div, norm_zpow, hn, div_self hπnn]

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
