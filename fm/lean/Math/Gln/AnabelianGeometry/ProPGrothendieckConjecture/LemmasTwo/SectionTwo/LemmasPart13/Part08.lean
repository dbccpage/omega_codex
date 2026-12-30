import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
variable {p : ℕ} [Fact p.Prime]
def isAdditiveSmallNearOne (k : ℤ_[p] → ℤ_[p]) : Prop := (∀ x ≠ 0, ∀ y ≠ 0, k (x * y) = k x + k y) ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ x, (p : ℤ_[p]) ^ N ∣ x → (p : ℤ_[p]) ^ m ∣ k (1 + x)
theorem padicInt_isUnit_iff_not_dvd {x : ℤ_[p]} : IsUnit x ↔ ¬ (p : ℤ_[p]) ∣ x := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one x) h⟩
theorem isUnit_one_add_of_dvd {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ x) : IsUnit (1 + x) := padicInt_isUnit_iff_not_dvd.2 fun o => PadicInt.prime_p.not_dvd_one ((dvd_add_left h).1 o)
theorem padicInt_exists_unit_mul_pow {x : ℤ_[p]} (h : x ≠ 0) : ∃ (i : ℕ) (u : ℤ_[p]ˣ), x = u * (p : ℤ_[p]) ^ i := ⟨_, _, PadicInt.unitCoeff_spec h⟩
theorem padicInt_eq_zero_of_forall_pow_dvd₁₃ {x : ℤ_[p]} (h : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ x) : x = 0 := by
  by_contra o
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.prime_p.not_isUnit o
  exact hn (h _)
theorem padicInt_exists_nat_add_pow_mul (z : ℤ_[p]) (N : ℕ) : ∃ (j : ℕ) (w : ℤ_[p]), z = j + (p : ℤ_[p]) ^ N * w := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec N z)
  exact ⟨_, w, by rw [← hw]; ring⟩
variable {k : ℤ_[p] → ℤ_[p]} (H : isAdditiveSmallNearOne k)
include H
theorem additive_character_map_one : k 1 = 0 := by
  have := H.1 1 one_ne_zero 1 one_ne_zero
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem additive_character_map_pow {w : ℤ_[p]} (h : w ≠ 0) (N : ℕ) : k (w ^ N) = N * k w := by
  induction N with
  | zero => simp [additive_character_map_one H]
  | succ N ih => rw [pow_succ, H.1 _ (pow_ne_zero _ h) _ h, ih]; push_cast; ring
theorem additive_character_one_add_add {x y : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) (hy : (p : ℤ_[p]) ∣ y) : ∃ e, x * y ∣ e ∧ k (1 + (x + y)) = k (1 + x) + k (1 + y) - k (1 + e) := by
  obtain ⟨u, hu⟩ := isUnit_one_add_of_dvd (dvd_add hx hy)
  refine ⟨x * y * (u⁻¹ : ℤ_[p]ˣ), Dvd.intro _ rfl, ?_⟩
  have e1 : (1 + x) * (1 + y) = (1 + (x + y)) * (1 + x * y * (u⁻¹ : ℤ_[p]ˣ)) := by
    linear_combination (-(x * y)) * u.mul_inv + (x * y * (u⁻¹ : ℤ_[p]ˣ)) * hu
  have e2 := congrArg k e1
  rw [H.1 _ (isUnit_one_add_of_dvd hx).ne_zero _ (isUnit_one_add_of_dvd hy).ne_zero, H.1 _ (isUnit_one_add_of_dvd (dvd_add hx hy)).ne_zero _ (isUnit_one_add_of_dvd ((hx.mul_right _).mul_right _)).ne_zero] at e2
  linear_combination -e2
theorem pow_dvd_apply_one_add_nat_mul_sub {i m : ℕ} (i1 : 1 ≤ i) {y : ℤ_[p]} (hy : (p : ℤ_[p]) ^ i ∣ y) (P : ∀ x, (p : ℤ_[p]) ^ (2 * i) ∣ x → (p : ℤ_[p]) ^ m ∣ k (1 + x)) (j : ℕ) :
    (p : ℤ_[p]) ^ m ∣ k (1 + j * y) - j * k (1 + y) := by
  have py : (p : ℤ_[p]) ∣ y := (dvd_pow_self _ (by omega)).trans hy
  induction j with
  | zero => simp [additive_character_map_one H]
  | succ j ih =>
    obtain ⟨e, e1, e2⟩ := additive_character_one_add_add H (py.mul_left (j : ℤ_[p])) py
    have e3 : (p : ℤ_[p]) ^ (2 * i) ∣ e := by
      refine Dvd.dvd.trans ?_ e1
      rw [two_mul, pow_add]
      exact mul_dvd_mul (hy.mul_left _) hy
    have e4 : k (1 + ((j + 1 : ℕ) : ℤ_[p]) * y) - ((j + 1 : ℕ) : ℤ_[p]) * k (1 + y) = (k (1 + j * y) - j * k (1 + y)) - k (1 + e) := by
      rw [show ((j + 1 : ℕ) : ℤ_[p]) * y = j * y + y by push_cast; ring, e2]
      push_cast
      ring
    rw [e4]
    exact dvd_sub ih (P e e3)
theorem pow_dvd_apply_one_add_padicInt_mul_sub {i m : ℕ} (i1 : 1 ≤ i) {y : ℤ_[p]} (hy : (p : ℤ_[p]) ^ i ∣ y) (P : ∀ x, (p : ℤ_[p]) ^ (2 * i) ∣ x → (p : ℤ_[p]) ^ m ∣ k (1 + x)) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ k (1 + z * y) - z * k (1 + y) := by
  have py : (p : ℤ_[p]) ∣ y := (dvd_pow_self _ (by omega)).trans hy
  obtain ⟨j, w, rfl⟩ := padicInt_exists_nat_add_pow_mul z (i + m)
  have d2 : (p : ℤ_[p]) ^ (2 * i) ∣ (p : ℤ_[p]) ^ (i + m) * w * y := by
    rw [two_mul, pow_add, pow_add]
    exact mul_dvd_mul (Dvd.intro ((p : ℤ_[p]) ^ m * w) (by ring)) hy
  obtain ⟨e, e1, e2⟩ := additive_character_one_add_add H (py.mul_left (j : ℤ_[p])) (py.mul_left ((p : ℤ_[p]) ^ (i + m) * w))
  have e4 : k (1 + ((j : ℤ_[p]) + (p : ℤ_[p]) ^ (i + m) * w) * y) - ((j : ℤ_[p]) + (p : ℤ_[p]) ^ (i + m) * w) * k (1 + y) =
      (k (1 + j * y) - j * k (1 + y)) + k (1 + (p : ℤ_[p]) ^ (i + m) * w * y) - k (1 + e) - (p : ℤ_[p]) ^ m * ((p : ℤ_[p]) ^ i * w * k (1 + y)) := by
    rw [add_mul, e2]
    ring
  rw [e4]
  exact dvd_sub (dvd_sub (dvd_add (pow_dvd_apply_one_add_nat_mul_sub H i1 hy P j) (P _ d2)) (P e ((d2.mul_left _).trans e1))) (Dvd.intro _ rfl)
theorem pow_succ_dvd_character_one_add {K m : ℕ} (K2 : 2 ≤ K) (P : ∀ x, (p : ℤ_[p]) ^ K ∣ x → (p : ℤ_[p]) ^ m ∣ k (1 + x)) : ∀ x, (p : ℤ_[p]) ^ (K + 1) ∣ x → (p : ℤ_[p]) ^ (m + 1) ∣ k (1 + x) := by
  obtain ⟨N, hN⟩ := H.2 (m + 1)
  have key : ∀ d : ℕ, (∀ x, (p : ℤ_[p]) ^ (K + 1 + d) ∣ x → (p : ℤ_[p]) ^ (m + 1) ∣ k (1 + x)) → ∀ x, (p : ℤ_[p]) ^ (K + 1) ∣ x → (p : ℤ_[p]) ^ (m + 1) ∣ k (1 + x) := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      refine fun Q => ih ?_
      rintro _ ⟨y, rfl⟩
      have hy : (p : ℤ_[p]) ^ (K + d) ∣ (p : ℤ_[p]) ^ (K + d) * y := Dvd.intro _ rfl
      have a := pow_dvd_apply_one_add_nat_mul_sub H (by omega) hy (fun x hx => Q x ((pow_dvd_pow _ (by omega)).trans hx)) p
      have b : (p : ℤ_[p]) ^ (m + 1) ∣ (p : ℤ_[p]) * k (1 + (p : ℤ_[p]) ^ (K + d) * y) := by
        rw [pow_succ']
        exact mul_dvd_mul_left _ (P _ ((pow_dvd_pow _ (by omega)).trans hy))
      have c := dvd_add a b
      rwa [sub_add_cancel, show (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (K + d) * y) = (p : ℤ_[p]) ^ (K + 1 + d) * y by ring] at c
  exact key N fun x hx => hN x ((pow_dvd_pow _ (by omega)).trans hx)
theorem lipschitz_pow_dvd_character_one_add_of_pow_add_two_dvd (m : ℕ) : ∀ x, (p : ℤ_[p]) ^ (m + 2) ∣ x → (p : ℤ_[p]) ^ m ∣ k (1 + x) := by
  induction m with
  | zero => exact fun x _ => by simp
  | succ m ih => exact pow_succ_dvd_character_one_add H (by omega) ih
end ProPGrothendieck.MotivicMarkedExtensions.G
