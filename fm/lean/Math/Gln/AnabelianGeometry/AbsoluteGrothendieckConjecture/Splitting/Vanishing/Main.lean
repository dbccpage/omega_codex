import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Vanishing.OrderBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters

namespace AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.DeterminantFactorization (Tor)
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}

theorem norm_natCast_prime_pow_complexPadic (k : ℕ) : ‖((p ^ k : ℕ) : ℂ_[p])‖ = ((p : ℝ) ^ k)⁻¹ := by
  rw [← map_natCast (GaussFieldAbelConverse.zc p), norm_zc_eq_norm₂, Nat.cast_pow, norm_pow, PadicInt.norm_p, inv_pow]

theorem one_le_mul_norm_natCast₃ {T : ℕ} (hT : T ≠ 0) : 1 ≤ (T : ℝ) * ‖(T : ℂ_[p])‖ := by
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hT p hp.out.ne_one
  have h1 : ‖(u : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (GaussFieldAbelConverse.zc p), norm_zc_eq_norm₂]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hl => hu ?_)
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (u : ℤ)).1 (by simpa using hl)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ u := by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hu (by simp [h0])
  have h3 : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.out.pos) e
  rw [Nat.cast_mul (α := ℂ_[p]), norm_mul, norm_natCast_prime_pow_complexPadic, h1]
  push_cast
  field_simp
  exact h2

theorem norm_sum_nthRoots_pow_le (k j : ℕ) :
    ‖∑ u ∈ Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]), u ^ j‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
  have hn : 0 < p ^ k := pow_pos hp.out.pos k
  have : NeZero (p ^ k) := ⟨hn.ne'⟩
  by_cases hc : ∀ u ∈ Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]), u ^ j = 1
  · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hz.card_nthRootsFinset, nsmul_eq_mul, mul_one, norm_natCast_prime_pow_complexPadic]
  · push Not at hc
    obtain ⟨v, hv, hvj⟩ := hc
    rw [Polynomial.mem_nthRootsFinset hn] at hv
    have hv0 : v ≠ 0 := fun h0 => by rw [h0, zero_pow hn.ne'] at hv; exact zero_ne_one hv
    have e : ∑ u ∈ Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]), v ^ j * u ^ j =
        ∑ u ∈ Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]), u ^ j := by
      refine Finset.sum_nbij' (fun u => v * u) (fun u => v⁻¹ * u) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        rw [Polynomial.mem_nthRootsFinset hn] at hu ⊢
        rw [mul_pow, hv, hu, one_mul]
      · intro u hu
        rw [Polynomial.mem_nthRootsFinset hn] at hu ⊢
        rw [mul_pow, inv_pow, hv, hu, inv_one, one_mul]
      · intro u _; exact inv_mul_cancel_left₀ hv0 u
      · intro u _; exact mul_inv_cancel_left₀ hv0 u
      · intro u _; rw [mul_pow]
    rw [← Finset.mul_sum, ← sub_eq_zero, ← sub_one_mul] at e
    rw [(mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hvj), norm_zero]
    positivity

theorem order_one_function_vanishing_of_hypothesis (hGb : GroupBasisCoefficientBound p) : Van_Cut p := by
  classical
  rintro h N g a ⟨c, w, hc, hN⟩ hg hE ha ⟨n1, c', hK⟩ ⟨c0, hc0⟩ ζ0 ⟨n, hζ0⟩
  obtain ⟨D, hD⟩ := values_at_torsion_points_bounded_nat hc hN hg hE ha
  choose! γ hγD hγ using hD
  obtain ⟨cG, hG⟩ := hGb h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨k0, hk0⟩ := exists_nat_ge ((D * c0 : ℕ) * (cG * (p : ℝ) ^ c'))
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, n1 ≤ k ∧ n ≤ k ∧ k0 ≤ k := ⟨n1 + n + k0, by omega, by omega, by omega⟩
  have hn : 0 < p ^ k := pow_pos hp.out.pos k
  have : NeZero (p ^ k) := ⟨hn.ne'⟩
  obtain ⟨x, hx, hxe⟩ := hG k a _ (ha _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ k)) ha (hK k hk1)
  set L : Finset (Fin h → ℂ_[p]) := Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p])
    with hL
  have hmem : ∀ ζ, ζ ∈ L ↔ ζ ∈ Lev p h k := fun ζ => by simp [hL, Lev, Polynomial.mem_nthRootsFinset hn]
  have htor : ∀ ζ ∈ L, Tor p ζ := fun ζ hζ => ⟨k, (hmem ζ).1 hζ⟩
  have hx0 : 0 ≤ cG * (p : ℝ) ^ ((k : ℝ) + c') := (norm_nonneg _).trans (hx 0)
  have h1 : ‖((∑ ζ ∈ L, γ ζ : ℕ) : ℂ_[p])‖ ≤ cG * (p : ℝ) ^ ((k : ℝ) + c') * (((p : ℝ) ^ k)⁻¹) ^ h := by
    have e : ((∑ ζ ∈ L, γ ζ : ℕ) : ℂ_[p]) = ∑ y : Fin h → ZMod (p ^ k), x y *
        ∏ i, ∑ u ∈ Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]), u ^ (y i).val := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun ζ hζ =>
        ((hγ ζ (htor ζ hζ)).symm.trans (hxe ζ ((hmem ζ).1 hζ))).trans (finsum_eq_sum_of_fintype _), Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, Finset.prod_univ_sum]
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hx y) ?_ (by positivity) hx0
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_sum_nthRoots_pow_le k _).trans ?_
    simp
  have h2 : (∑ ζ ∈ L, γ ζ) * p ^ (2 * k) ≤ D * c0 * p ^ (k * h) := by
    set B := L.filter fun ζ => ¬ ∃ t : ℤ, t ≤ 0 ∧ evA p ζ a = t with hB
    have e : {ζ | ζ ∈ Lev p h k ∧ ¬ ∃ t : ℤ, t ≤ 0 ∧ evA p ζ a = t} = (B : Set (Fin h → ℂ_[p])) := by
      ext ζ; simp only [hB, Finset.coe_filter, hmem, Set.mem_setOf_eq]
    have h3 := hc0 k
    rw [e, Set.ncard_coe_finset] at h3
    have h4 : ∑ ζ ∈ L, γ ζ = ∑ ζ ∈ B, γ ζ := by
      refine (Finset.sum_filter_of_ne fun ζ hζ h0 => ?_).symm
      rintro ⟨t, ht, e⟩
      rw [hγ ζ (htor ζ hζ)] at e
      have : (γ ζ : ℤ) = t := by exact_mod_cast e
      omega
    have h5 : ∑ ζ ∈ B, γ ζ ≤ B.card * D :=
      Finset.sum_le_card_nsmul _ _ _ fun ζ hζ => hγD ζ (htor ζ (Finset.mem_filter.1 hζ).1)
    calc _ ≤ B.card * D * p ^ (2 * k) := Nat.mul_le_mul_right _ (h4 ▸ h5)
      _ = D * (B.card * p ^ (2 * k)) := by ring
      _ ≤ D * (c0 * p ^ (k * h)) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  have h6 : ∑ ζ ∈ L, γ ζ = 0 := by
    by_contra hT
    have h7 := one_le_mul_norm_natCast₃ (p := p) hT
    set T := ∑ ζ ∈ L, γ ζ
    have h8 : (T : ℝ) * ((p : ℝ) ^ k * (p : ℝ) ^ k) ≤ (D * c0 : ℕ) * ((p : ℝ) ^ k) ^ h := by
      rw [← pow_add, ← two_mul, ← pow_mul]; exact_mod_cast h2
    have hq : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
    have h9 : (p : ℝ) ^ k * (p : ℝ) ^ k ≤ ((D * c0 : ℕ) * (cG * (p : ℝ) ^ c')) * (p : ℝ) ^ k := by
      calc _ ≤ (T : ℝ) * ‖(T : ℂ_[p])‖ * ((p : ℝ) ^ k * (p : ℝ) ^ k) := le_mul_of_one_le_left (by positivity) h7
        _ = (T : ℝ) * ((p : ℝ) ^ k * (p : ℝ) ^ k) * ‖(T : ℂ_[p])‖ := by ring
        _ ≤ (D * c0 : ℕ) * ((p : ℝ) ^ k) ^ h * (cG * (p : ℝ) ^ ((k : ℝ) + c') * (((p : ℝ) ^ k)⁻¹) ^ h) :=
          mul_le_mul h8 h1 (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [Real.rpow_add hp0, Real.rpow_natCast, inv_pow]
          field_simp
    have h10 : (p : ℝ) ^ k ≤ k0 := (le_of_mul_le_mul_right h9 hq).trans hk0
    have h11 : p ^ k ≤ k0 := by exact_mod_cast h10
    have := Nat.lt_pow_self (n := k) hp.out.one_lt
    omega
  have hz : ζ0 ∈ L := (hmem ζ0).2 fun i => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
    rw [pow_add, pow_mul, hζ0 i, one_pow]
  rw [hγ ζ0 ⟨n, hζ0⟩, Finset.sum_eq_zero_iff.1 h6 ζ0 hz, Nat.cast_zero]

end
end AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
