import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Polynomial
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace Cores

theorem bilin_sq_le {E : Type} [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) (x y : E) : B x y ^ 2 ≤ B x x * B y y := by
  have h : ∀ t : ℝ, 0 ≤ B x x * (t * t) + 2 * B x y * t + B y y := by
    intro t
    have h1 := hp (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [hs y x] at h1
    linarith
  have h2 := discrim_le_zero h
  unfold discrim at h2
  linarith

end Cores

open Cores in
theorem s_large : St_large := by
  intro E _ _ B hs hp K b σ A D e hK hA h1 h2
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e1 : K * A ≤ B b (∑ i, σ i) := by
    rw [map_sum]
    calc (K : ℝ) * A = ∑ _i : Fin K, A := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
  have e3 : ∀ i, B (σ i) (∑ j, σ j) ≤ D + K * e := by
    intro i
    rw [map_sum]
    calc _ ≤ ∑ j : Fin K, (e + if i = j then D else 0) := Finset.sum_le_sum fun j _ => by convert h2 i j
      _ = D + K * e := by simp [Finset.sum_add_distrib, add_comm]
  have e2 : B (∑ i, σ i) (∑ i, σ i) ≤ K * (D + K * e) := by
    calc B (∑ i, σ i) (∑ i, σ i) = ∑ i, B (σ i) (∑ j, σ j) := by rw [map_sum B, LinearMap.sum_apply]
      _ ≤ ∑ _i : Fin K, (D + K * e) := Finset.sum_le_sum fun i _ => e3 i
      _ = _ := by simp; ring
  have e4 := bilin_sq_le B hs hp b (∑ i, σ i)
  have e5 : (K * A) ^ 2 ≤ B b (∑ i, σ i) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
  have e6 := mul_le_mul_of_nonneg_left e2 (hp b)
  refine le_of_mul_le_mul_left ?_ hK'
  nlinarith

namespace Cores

def reciprocalRootPoly (a : Multiset ℂ) : ℂ[X] := (a.map fun z => 1 - C z * X).prod

theorem coe_reciprocalRootPoly (a : Multiset ℂ) :
    (reciprocalRootPoly a : PowerSeries ℂ) = (a.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod := by
  unfold reciprocalRootPoly
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Polynomial.coe_mul, ih]
    simp

theorem reciprocalRootPoly_eq_C_mul_prod_X_sub_C (a : Multiset ℂ) (ha : ∀ z ∈ a, ‖z‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ reciprocalRootPoly a = C u * ((a.map (·⁻¹)).map fun z => X - C z).prod := by
  unfold reciprocalRootPoly
  induction a using Multiset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons z a ih =>
    obtain ⟨u, hu, h⟩ := ih fun y hy => ha y (Multiset.mem_cons_of_mem hy)
    have hz : ‖z‖ = 1 := ha z (Multiset.mem_cons_self _ _)
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    refine ⟨-z * u, by simp [hz, hu], ?_⟩
    have h1 : (C z * C z⁻¹ : ℂ[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ hz0, C_1]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [h, C_mul, C_neg]
    generalize (Multiset.map (fun z => X - C z) (Multiset.map (fun x : ℂ => x⁻¹) a)).prod = p
    linear_combination (-(C u * p)) * h1

theorem natDegree_leadingCoeff_roots_reciprocalRootPoly (a : Multiset ℂ) (ha : ∀ z ∈ a, ‖z‖ = 1) :
    (reciprocalRootPoly a).natDegree = a.card ∧ ‖(reciprocalRootPoly a).coeff a.card‖ = 1 ∧ (reciprocalRootPoly a).roots = a.map (·⁻¹) := by
  obtain ⟨u, hu, h⟩ := reciprocalRootPoly_eq_C_mul_prod_X_sub_C a ha
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hd : ((a.map (·⁻¹)).map fun z => X - C z).prod.natDegree = a.card := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
  have hm : ((a.map (·⁻¹)).map fun z => X - C z).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  refine ⟨?_, ?_, ?_⟩
  · rw [h, natDegree_C_mul hu0, hd]
  · rw [h, coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one, hu]
  · rw [h, roots_C_mul _ hu0, roots_multiset_prod_X_sub_C]

theorem coeff_zero_reciprocalRootPoly (a : Multiset ℂ) : (reciprocalRootPoly a).coeff 0 = 1 := by
  unfold reciprocalRootPoly
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih => rw [Multiset.map_cons, Multiset.prod_cons, mul_coeff_zero, ih]; simp

theorem coef_rec {p q : ℂ[X]} {g : ℕ → ℂ} (h : PowerSeries.mk g * (q : PowerSeries ℂ) = p) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), q.coeff i * g (k - i) = p.coeff k := by
  have h1 := congrArg (PowerSeries.coeff k) h
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  simpa using h1

theorem coef_back {p q : ℂ[X]} {g : ℕ → ℂ} {n : ℕ} (h : PowerSeries.mk g * (q : PowerSeries ℂ) = p) (hp : p.natDegree = n)
    (hq : q.natDegree = n) (h1 : ‖q.coeff n‖ = 1) (m : ℕ) (W : ℝ) (hW : ∀ j, m + 2 ≤ j → j < m + 2 + n → ‖g j‖ ≤ W) :
    ‖g (m + 1)‖ ≤ (∑ i ∈ Finset.range n, ‖q.coeff i‖) * W := by
  have e := coef_rec h (m + 1 + n)
  rw [coeff_eq_zero_of_natDegree_lt (p := p) (by omega)] at e
  have e2 : ∑ i ∈ Finset.range (n + 1), q.coeff i * g (m + 1 + n - i) = 0 := by
    rw [← e]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega), zero_mul]
  rw [Finset.sum_range_succ, Nat.add_sub_cancel] at e2
  have e3 : q.coeff n * g (m + 1) = -∑ i ∈ Finset.range n, q.coeff i * g (m + 1 + n - i) := by linear_combination e2
  calc ‖g (m + 1)‖ = ‖q.coeff n * g (m + 1)‖ := by rw [norm_mul, h1, one_mul]
    _ = ‖∑ i ∈ Finset.range n, q.coeff i * g (m + 1 + n - i)‖ := by rw [e3, norm_neg]
    _ ≤ ∑ i ∈ Finset.range n, ‖q.coeff i‖ * W := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hW _ (by omega) (by omega)) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem coef_start {p q : ℂ[X]} {g : ℕ → ℂ} {n : ℕ} (h : PowerSeries.mk g * (q : PowerSeries ℂ) = p) (hp : p.natDegree = n)
    (hq : q.natDegree = n) (h0 : g 0 = 1) (hne : p ≠ q) : ∃ j, 1 ≤ j ∧ j < 1 + n ∧ g j ≠ 0 := by
  by_contra hc
  have hz : ∀ j, 1 ≤ j → j < 1 + n → g j = 0 := fun j a b => by
    by_contra c
    exact hc ⟨j, a, b, c⟩
  apply hne
  ext k
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [← coef_rec h k, Finset.sum_range_succ, Nat.sub_self, h0, mul_one, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hz _ (by omega) (by omega), mul_zero]

end Cores

open Cores in
theorem s_coef : St_coef := by
  intro a b g hab hc hu h
  rw [← coe_reciprocalRootPoly, ← coe_reciprocalRootPoly] at h
  obtain ⟨da, -, ra⟩ := natDegree_leadingCoeff_roots_reciprocalRootPoly a fun z hz => hu z (Multiset.mem_add.2 (Or.inl hz))
  obtain ⟨db, lb, rb⟩ := natDegree_leadingCoeff_roots_reciprocalRootPoly b fun z hz => hu z (Multiset.mem_add.2 (Or.inr hz))
  rw [hc] at da
  have hne : reciprocalRootPoly a ≠ reciprocalRootPoly b := by
    intro e
    rw [e, rb] at ra
    exact hab (Multiset.map_injective inv_injective ra).symm
  have h0 : g 0 = 1 := by
    have := coef_rec h 0
    simpa [coeff_zero_reciprocalRootPoly] using this
  obtain ⟨j₁, l₁, u₁, n₁⟩ := coef_start h da db h0 hne
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range b.card, ‖(reciprocalRootPoly b).coeff i‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨c, c0, c1, c2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ ‖g j₁‖ ∧ c * (S + 1) ≤ 1 := by
    refine ⟨min ‖g j₁‖ (1 / (S + 1)), lt_min (norm_pos_iff.2 n₁) (by positivity), min_le_left _ _, ?_⟩
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have c3 : c ≤ 1 := by nlinarith
  have key : ∀ m, ∃ j, m + 1 ≤ j ∧ j < m + 1 + b.card ∧ c ^ (m + 1) ≤ ‖g j‖ := by
    intro m
    induction m with
    | zero => exact ⟨j₁, by omega, by omega, by simpa using c1⟩
    | succ m ih =>
      obtain ⟨j, l, u, w⟩ := ih
      have cm : 0 < c ^ (m + 1) := by positivity
      by_cases hj : j = m + 1
      · subst hj
        by_contra hn
        have hb := coef_back h da db lb m (c ^ (m + 1 + 1)) fun j x y => by
          by_contra z
          exact hn ⟨j, x, y, (not_le.1 z).le⟩
        rw [← hS, pow_succ c (m + 1)] at hb
        nlinarith [mul_pos cm c0, mul_le_mul_of_nonneg_left c2 cm.le]
      · exact ⟨j, by omega, by omega, (pow_le_pow_of_le_one c0.le c3 (by omega)).trans w⟩
  refine ⟨c, c0, fun j₀ => ?_⟩
  cases j₀ with
  | zero => exact ⟨0, le_rfl, by omega, by simpa [h0] using c3⟩
  | succ m =>
    obtain ⟨j, l, u, w⟩ := key m
    exact ⟨j, l, u, (pow_le_pow_of_le_one c0.le c3 (by omega)).trans w⟩

end UnramifiedPlaces.PotentialAutomorphy
