import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicPower

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] padicIntAlgebraOfPadicAlgebra isScalarTower_padicInt_padic₂

section

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

theorem principalCongruenceSubgroup_eq_one_of_pow_coprime {A : Matrix.GeneralLinearGroup (Fin 2) E} (hA : A ∈ principalCongruenceSubgroup l E 2)
    {m : ℕ} (hm : Nat.Coprime m l) (h : A ^ m = 1) : A = 1 := by
  have hmem : ∀ M : ℕ, A ∈ principalCongruenceSubgroup l E M := by
    intro M
    have ha : A ^ m ∈ principalCongruenceSubgroup l E (M + 2) := by rw [h]; exact Subgroup.one_mem _
    have hb : A ^ (l ^ (M + 2)) ∈ principalCongruenceSubgroup l E (M + 2) :=
      principalCongruenceSubgroup_mono (by omega) (pow_prime_pow_mem_principalCongruenceSubgroup hA (M + 2))
    exact principalCongruenceSubgroup_mono (by omega)
      (mem_subgroup_of_coprime_pow_mem_via_bezout _ A m _ (Nat.Coprime.pow_right _ hm) ha hb)
  apply Units.ext
  rw [Units.val_one, ← sub_eq_zero]
  ext i j
  rw [Matrix.zero_apply]
  exact eq_zero_of_forall_isIntegral_div_pow _ fun M => (hmem M).1 i j

omit [FiniteDimensional ℚ_[l] E] in
theorem isIntegralMultiplePow_of_succ_nsmul {n : ℕ} {u : Matrix (Fin 2) (Fin 2) E}
    (h : IsIntegralMultiplePow l E (n + 1) (l • u)) : IsIntegralMultiplePow l E n u := fun i j => by
  have hl := (natCast_prime_ne_zero_of_padic_algebra : (l : E) ≠ 0)
  have e : (l • u) i j / (l : E) ^ (n + 1) = u i j / (l : E) ^ n := by
    rw [Matrix.smul_apply, nsmul_eq_mul, pow_succ]; field_simp
  rw [← e]; exact h i j

omit [FiniteDimensional ℚ_[l] E] in
theorem isIntegralMultiplePow_succ_of_pow_prime_eq_one {m : ℕ} (hm : 2 ≤ m) {x : Matrix (Fin 2) (Fin 2) E}
    (hu : IsIntegralMultiplePow l E m (x - 1)) (h : x ^ l = 1) : IsIntegralMultiplePow l E (m + 1) (x - 1) := by
  have hx0 : IsIntegralMultiplePow l E 0 x := by
    have := isIntegralMultiplePow_add isIntegralMultiplePow_zero_one (isIntegralMultiplePow_of_le (Nat.zero_le m) hu)
    rwa [add_sub_cancel] at this
  have hi : ∀ i : ℕ, IsIntegralMultiplePow l E m (x ^ i - 1) := by
    intro i
    rw [← geom_sum_mul]
    have := isIntegralMultiplePow_mul (isIntegralMultiplePow_sum (Finset.range i) (fun t => x ^ t)
      (fun t _ => isIntegralMultiplePow_zero_pow hx0 t)) hu
    rwa [zero_add] at this
  have e : x ^ l - 1 = (∑ i ∈ Finset.range l, (x ^ i - 1)) * (x - 1) + l • (x - 1) := by
    rw [← geom_sum_mul, Finset.sum_sub_distrib, sub_mul, Finset.sum_const,
      Finset.card_range, smul_mul_assoc, one_mul]
    abel
  have e2 : l • (x - 1) = 0 - (∑ i ∈ Finset.range l, (x ^ i - 1)) * (x - 1) := by
    rw [h, sub_self] at e
    rw [e]; abel
  apply isIntegralMultiplePow_of_succ_nsmul
  rw [e2]
  refine isIntegralMultiplePow_sub (isIntegralMultiplePow_zero _) ?_
  refine isIntegralMultiplePow_of_le (by omega : m + 1 + 1 ≤ m + m) ?_
  exact isIntegralMultiplePow_mul (isIntegralMultiplePow_sum _ _ fun i _ => hi i) hu

omit [FiniteDimensional ℚ_[l] E] in
theorem mem_principalCongruenceSubgroup_succ_of_pow_eq_one {m : ℕ} (hm : 2 ≤ m) {A : Matrix.GeneralLinearGroup (Fin 2) E}
    (hA : A ∈ principalCongruenceSubgroup l E m) (h : A ^ l = 1) : A ∈ principalCongruenceSubgroup l E (m + 1) := by
  refine ⟨isIntegralMultiplePow_succ_of_pow_prime_eq_one hm hA.1 ?_, isIntegralMultiplePow_succ_of_pow_prime_eq_one hm hA.2 ?_⟩
  · rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  · rw [← Units.val_pow_eq_pow_val, inv_pow, h, inv_one, Units.val_one]

theorem eq_one_of_pow_prime_of_mem_congruence {A : Matrix.GeneralLinearGroup (Fin 2) E} (hA : A ∈ principalCongruenceSubgroup l E 2)
    (h : A ^ l = 1) : A = 1 := by
  have hmem : ∀ n : ℕ, A ∈ principalCongruenceSubgroup l E (n + 2) := by
    intro n
    induction n with
    | zero => simpa using hA
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega]
      exact mem_principalCongruenceSubgroup_succ_of_pow_eq_one (by omega) ih h
  apply Units.ext
  rw [Units.val_one, ← sub_eq_zero]
  ext i j
  rw [Matrix.zero_apply]
  exact eq_zero_of_forall_isIntegral_div_pow _ fun M => (principalCongruenceSubgroup_mono (by omega) (hmem M)).1 i j

theorem principalCongruenceSubgroup_two_torsionFree {A : Matrix.GeneralLinearGroup (Fin 2) E} (hA : A ∈ principalCongruenceSubgroup l E 2)
    {k : ℕ} (hk : 1 ≤ k) (h : A ^ k = 1) : A = 1 := by
  induction k using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    rcases Nat.coprime_or_dvd_of_prime (Fact.out : l.Prime) k with hc | hd
    · exact principalCongruenceSubgroup_eq_one_of_pow_coprime hA hc.symm h
    · obtain ⟨k', rfl⟩ := hd
      have hl1 := (Fact.out : l.Prime).one_lt
      have hk' : 1 ≤ k' := by
        rcases Nat.eq_zero_or_pos k' with h0 | h0
        · subst h0; simp at hk
        · exact h0
      have hlt : k' < l * k' := by nlinarith
      have h1 : A ^ l = 1 := ih k' hlt (Subgroup.pow_mem _ hA l) hk' (by rw [← pow_mul]; exact h)
      exact eq_one_of_pow_prime_of_mem_congruence hA h1

end

theorem exists_map_pow_eq_one_of_finite_image {G H : Type*} [Monoid G] [Group H] (f : G →* H) (S : Set G) (g : G)
    (hS : (f '' S).Finite) (hpow : ∀ n : ℕ, g ^ n ∈ S) : ∃ k : ℕ, 1 ≤ k ∧ f g ^ k = 1 := by
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => f (g ^ n))
    (fun n => Set.mem_image_of_mem f (hpow n)) hS
  refine ⟨n - m, by omega, ?_⟩
  simp only [map_pow] at he
  have : f g ^ n = f g ^ m * f g ^ (n - m) := by rw [← pow_add]; congr 1; omega
  rw [he] at this
  exact (mul_eq_left.mp this.symm)

theorem inertAt_mul₂ {K : Type} [Field K] {w : ValuationSubring (HE.Cl K)} {g h : HE.GK K}
    (hg : HE.InertAt g w) (hh : HE.InertAt h w) : HE.InertAt (g * h) w := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.1, hh.1]
  · rw [AlgEquiv.mul_apply]
    have hb : h a - a ∈ w := w.sub_mem ((hh.1 a).2 ha) ha
    have hbv := hh.2 a ha
    have hgb := hg.2 _ hb
    have e : g (h a) - a = (g (h a - a) - (h a - a)) + (h a - a) + (g a - a) := by
      rw [map_sub]; ring
    rw [e]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hgb hbv) (hg.2 a ha)

theorem inertAt_pow {K : Type} [Field K] {w : ValuationSubring (HE.Cl K)} {g : HE.GK K}
    (hg : HE.InertAt g w) (n : ℕ) : HE.InertAt (g ^ n) w := by
  induction n with
  | zero =>
    refine ⟨fun a => by simp, fun a _ => ?_⟩
    simp
  | succ n ih => rw [pow_succ]; exact inertAt_mul₂ ih hg

end G
end PadicSections

