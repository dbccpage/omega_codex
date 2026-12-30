import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

theorem low_of_le₂ {V : Type} {s s' : ℕ} {F : MvPolynomial V ℤ} (h : Low s F) (hs : s ≤ s') : Low s' F :=
  ⟨h.1.trans hs, fun μ => (h.2 μ).trans (pow_le_pow_right₀ (by norm_num) hs)⟩

def exponentsDegreeLt (n M : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin M)).image fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)).filter
    fun β => β.degree < M

theorem mem_exponentsDegreeLt {n M : ℕ} {β : Fin n →₀ ℕ} : β ∈ exponentsDegreeLt n M ↔ β.degree < M := by
  unfold exponentsDegreeLt
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨β i, (Finsupp.le_degree i β).trans_lt h⟩,
    Finset.mem_univ _, ?_⟩, h⟩⟩
  ext i; simp

theorem card_exponentsDegreeLt_le (n M : ℕ) : (exponentsDegreeLt n M).card ≤ M ^ n := by
  unfold exponentsDegreeLt
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem one_le_log_two_add_two (M : ℕ) : 1 ≤ Nat.log 2 (M + 2) := Nat.log_pos (by norm_num) (by omega)

theorem succ_le_two_pow_two_mul_log (M : ℕ) : M + 1 ≤ 2 ^ (2 * Nat.log 2 (M + 2)) := by
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (M + 2)
  have h2 := one_le_log_two_add_two M
  calc M + 1 ≤ 2 ^ (Nat.log 2 (M + 2)).succ := by omega
    _ ≤ 2 ^ (2 * Nat.log 2 (M + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem succ_le_succ_mul_log (M : ℕ) : M + 1 ≤ (M + 1) * Nat.log 2 (M + 2) := by
  have := one_le_log_two_add_two M
  calc M + 1 = (M + 1) * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ this

theorem factorial_le_two_pow_succ_mul_log (M : ℕ) : M.factorial ≤ 2 ^ (2 * ((M + 1) * Nat.log 2 (M + 2))) := by
  calc M.factorial ≤ M ^ M := Nat.factorial_le_pow M
    _ ≤ (2 ^ (2 * Nat.log 2 (M + 2))) ^ M := Nat.pow_le_pow_left (by have := succ_le_two_pow_two_mul_log M; omega) M
    _ = 2 ^ (2 * Nat.log 2 (M + 2) * M) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
      rw [mul_assoc, mul_comm (Nat.log 2 (M + 2)) M]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ M)))

theorem pow_le_two_pow_succ_mul_log (M n : ℕ) : M ^ n ≤ 2 ^ (2 * n * ((M + 1) * Nat.log 2 (M + 2))) := by
  calc M ^ n ≤ (2 ^ (2 * Nat.log 2 (M + 2))) ^ n := Nat.pow_le_pow_left (by have := succ_le_two_pow_two_mul_log M; omega) n
    _ = 2 ^ (2 * Nat.log 2 (M + 2) * n) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
      have h1 : Nat.log 2 (M + 2) ≤ (M + 1) * Nat.log 2 (M + 2) := Nat.le_mul_of_pos_left _ (by omega)
      calc 2 * Nat.log 2 (M + 2) * n = 2 * n * Nat.log 2 (M + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1)

theorem map_centre_eq_centre_comp {Γ I A A' : Type} [CommRing A] [CommRing A'] {B : ℕ} (f : A →+* A') (κ : ℕ)
    (g g' : Γ → A) (u : A) (ξ : I → A) (a : Ax Γ I B) :
    f (cen κ g g' u ξ a) = cen κ (f ∘ g) (f ∘ g') (f u) (f ∘ ξ) a := by
  rcases a with ((⟨γ, b⟩ | _) | ⟨o, e⟩)
  · cases b <;> rfl
  · rfl
  · rcases o with _ | (γ | i)
    · simp [cen, map_ofNat]
    · simp [cen]
    · simp [cen]

theorem tsum_mem_of_isClosed_of_add_mem {α E : Type} [AddCommGroup E] [TopologicalSpace E] [T2Space E] {S : Set E}
    (hS : IsClosed S) (h0 : (0 : E) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {f : α → E} (hf : ∀ a, f a ∈ S) :
    ∑' a, f a ∈ S := by
  by_cases h : Summable f
  · exact hS.mem_of_tendsto h.hasSum (Filter.Eventually.of_forall fun s =>
      Finset.sum_induction f (· ∈ S) (fun a b ha hb => hadd a ha b hb) h0 fun a _ => hf a)
  · rw [tsum_eq_zero_of_not_summable h]; exact h0

theorem hasPolynomialGrowthCoeff_sum_mul_and_eval {p n : ℕ} [Fact p.Prime] {x : Fin n → ℂ_[p]} (hx : ∀ i, ‖x i‖ < 1) {J : Type} (A : Finset J)
    (f g : J → MvPowerSeries (Fin n) ℂ_[p]) (hf : ∀ j, HasPolynomialGrowthCoeff (f j)) (hg : ∀ j, HasPolynomialGrowthCoeff (g j)) :
    HasPolynomialGrowthCoeff (∑ j ∈ A, f j * g j) ∧ sm x (∑ j ∈ A, f j * g j) = ∑ j ∈ A, sm x (f j) * sm x (g j) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨hasPolynomialGrowthCoeff_zero, by simpa using sm_const₂ x 0⟩
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hm := hasPolynomialGrowthCoeff_mul (hf a) (hg a)
    exact ⟨hasPolynomialGrowthCoeff_add hm ih.1, by rw [sm_add hx hm ih.1, sm_mul hx (hf a) (hg a), ih.2]⟩

theorem padicComplex_norm_inv_natCast_le {p : ℕ} [Fact p.Prime] {N : ℕ} (hN : N ≠ 0) : ‖((N : ℂ_[p]))⁻¹‖ ≤ N := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p (Nat.Prime.one_lt Fact.out).ne'
  have hp : (1 : ℝ) < p := by exact_mod_cast (Nat.Prime.one_lt Fact.out)
  have e1 : ‖((p ^ v * m : ℕ) : ℂ_[p])‖ = ‖((p : ℚ_[p]) ^ v)‖ * ‖((m : ℚ_[p]))‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Nat.cast_mul, Nat.cast_pow, norm_mul]
  have e2 : ‖((m : ℚ_[p]))‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  rw [norm_inv, e1, e2, mul_one, Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_inv]
  have hm0 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hm)
  push_cast
  calc (p : ℝ) ^ v = (p : ℝ) ^ v * 1 := (mul_one _).symm
    _ ≤ (p : ℝ) ^ v * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hm0) (by positivity)

end MumfordTateTateForms.LU.S
