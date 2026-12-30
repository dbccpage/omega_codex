import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
variable {p : ℕ} [Fact p.Prime] {k : ℤ_[p] → ℤ_[p]} (H : isAdditiveSmallNearOne k)
def knF (k : ℤ_[p] → ℤ_[p]) (α β A B : ℤ_[p]) : ℤ_[p] := A * k A + B * k B - (A + B) * k (A + B) + A * α + B * β
include H
theorem dvd_sq_mul_character_one_add (x : ℤ_[p]) : x ∣ (p : ℤ_[p]) ^ 2 * k (1 + x) := by
  by_cases h : x = 0
  · rw [h, add_zero, additive_character_map_one H, mul_zero]
  obtain ⟨i, u, rfl⟩ := padicInt_exists_unit_mul_pow h
  rw [Units.mul_left_dvd]
  by_cases hi : i ≤ 2
  · exact (pow_dvd_pow _ hi).mul_right _
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  exact (dvd_of_eq (by ring)).trans (mul_dvd_mul_left ((p : ℤ_[p]) ^ 2) (lipschitz_pow_dvd_character_one_add_of_pow_add_two_dvd H m _ (Dvd.intro_left (u : ℤ_[p]) rfl)))
theorem sq_dvd_sq_mul_apply_one_add_mul_sub {y : ℤ_[p]} (hy : (p : ℤ_[p]) ∣ y) (z : ℤ_[p]) : y ^ 2 ∣ (p : ℤ_[p]) ^ 2 * (k (1 + z * y) - z * k (1 + y)) := by
  by_cases h : y = 0
  · subst h
    simp [additive_character_map_one H]
  obtain ⟨i, u, rfl⟩ := padicInt_exists_unit_mul_pow h
  have i1 : 1 ≤ i := by
    by_contra o
    obtain rfl : i = 0 := by omega
    exact padicInt_isUnit_iff_not_dvd.1 u.isUnit (by simpa using hy)
  have a := pow_dvd_apply_one_add_padicInt_mul_sub H i1 (Dvd.intro_left (u : ℤ_[p]) rfl) (m := 2 * i - 2) (fun x hx => lipschitz_pow_dvd_character_one_add_of_pow_add_two_dvd H (2 * i - 2) x (by rwa [show 2 * i - 2 + 2 = 2 * i by omega])) z
  rw [mul_pow, ← Units.val_pow_eq_pow_val, Units.mul_left_dvd]
  exact (dvd_of_eq (by rw [← pow_mul, ← pow_add]; congr 1; omega)).trans (mul_dvd_mul_left ((p : ℤ_[p]) ^ 2) a)
theorem zero_near_one_or_injective : (∀ x, (p : ℤ_[p]) ∣ x → k (1 + x) = 0) ∨ ∀ x, (p : ℤ_[p]) ^ 2 ∣ x → k (1 + x) = 0 → x = 0 := by
  by_contra o
  obtain ⟨o1, o2⟩ := not_or.1 o
  push Not at o2
  obtain ⟨x0, d0, z0, n0⟩ := o2
  refine o1 fun x hx => ?_
  obtain ⟨K, u, rfl⟩ := padicInt_exists_unit_mul_pow n0
  have K2 : 2 ≤ K := (pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 ((Units.dvd_mul_left).1 d0)
  have all : ∀ m : ℕ, ∀ y, (p : ℤ_[p]) ^ K ∣ y → (p : ℤ_[p]) ^ m ∣ k (1 + y) := by
    intro m
    induction m with
    | zero => exact fun y _ => by simp
    | succ m ih =>
      have Q := pow_succ_dvd_character_one_add H K2 ih
      rintro _ ⟨y, rfl⟩
      have a := pow_dvd_apply_one_add_padicInt_mul_sub H (by omega : 1 ≤ K) (Dvd.intro_left (u : ℤ_[p]) rfl) (fun x hx => Q x ((pow_dvd_pow _ (by omega)).trans hx)) (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * y)
      rwa [z0, mul_zero, sub_zero, show ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * y * (u * (p : ℤ_[p]) ^ K) = (p : ℤ_[p]) ^ K * y by linear_combination (y * (p : ℤ_[p]) ^ K) * u.inv_mul] at a
  have d := dvd_sub_pow_of_dvd_sub (R := ℤ_[p]) (p := p) (a := 1 + x) (b := 1) (by simpa using hx) K
  rw [one_pow] at d
  have e : k (1 + ((1 + x) ^ p ^ K - 1)) = 0 := padicInt_eq_zero_of_forall_pow_dvd₁₃ fun m => all m _ ((pow_dvd_pow _ (Nat.le_succ K)).trans d)
  rw [add_sub_cancel, additive_character_map_pow H (isUnit_one_add_of_dvd hx).ne_zero] at e
  exact (mul_eq_zero.1 e).resolve_left (by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos K).ne')
theorem exists_character_difference_relation {α β A B m h' : ℤ_[p]} {v : ℕ} (uB : IsUnit B) (um : IsUnit m) (e : A + B = (p : ℤ_[p]) ^ v * m)
    (E : knF k α β A (B + (p : ℤ_[p]) ^ (v + 1) * h') = knF k α β A B) :
    ∃ r, (p : ℤ_[p]) ^ (v + 1) * h' * ((p : ℤ_[p]) ^ (2 * v + 2) * (k B - k (A + B) + β) + (p : ℤ_[p]) ^ (v + 1) * h' * r) = 0 := by
  obtain ⟨b, rfl⟩ := uB
  obtain ⟨μ, rfl⟩ := um
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = (p : ℤ_[p]) * h' * (μ⁻¹ : ℤ_[p]ˣ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (A + b) * ((b⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := ⟨_, rfl⟩
  have px : (p : ℤ_[p]) ∣ x2 := hx2 ▸ Dvd.intro _ (mul_assoc _ _ _).symm
  have e7 : (b : ℤ_[p]) * z = A + b := by rw [hz]; linear_combination (A + b) * b.mul_inv
  have e8 : (A + b) * x2 = (p : ℤ_[p]) ^ (v + 1) * h' := by rw [hx2]; linear_combination ((p : ℤ_[p]) * h' * (μ⁻¹ : ℤ_[p]ˣ)) * e + ((p : ℤ_[p]) ^ v * p * h') * μ.mul_inv
  have e6 : (p : ℤ_[p]) ^ v * x2 = (p : ℤ_[p]) ^ (v + 1) * h' * (μ⁻¹ : ℤ_[p]ˣ) := by rw [hx2]; ring
  have n0 : A + (b : ℤ_[p]) ≠ 0 := e ▸ mul_ne_zero (pow_ne_zero _ PadicInt.prime_p.ne_zero) μ.ne_zero
  have e1 : k (b + (p : ℤ_[p]) ^ (v + 1) * h') = k b + k (1 + z * x2) := by
    rw [← H.1 _ b.ne_zero _ (isUnit_one_add_of_dvd (px.mul_left z)).ne_zero]
    exact congrArg k (by linear_combination (-1 : ℤ_[p]) * e8 - x2 * e7)
  have e2 : k (A + (b + (p : ℤ_[p]) ^ (v + 1) * h')) = k (A + b) + k (1 + x2) := by
    rw [← H.1 _ n0 _ (isUnit_one_add_of_dvd px).ne_zero]
    exact congrArg k (by linear_combination (-1 : ℤ_[p]) * e8)
  obtain ⟨r1, hr1⟩ := dvd_sq_mul_character_one_add H x2
  obtain ⟨r2, hr2⟩ := sq_dvd_sq_mul_apply_one_add_mul_sub H px z
  unfold knF at E
  generalize (p : ℤ_[p]) ^ (v + 1) * h' = h at *
  refine ⟨(z - 1) * (p : ℤ_[p]) ^ v * (μ⁻¹ : ℤ_[p]ˣ) * r1 + (b + h) * ((μ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 * r2, ?_⟩
  linear_combination ((p : ℤ_[p]) ^ v) ^ 2 * (p : ℤ_[p]) ^ 2 * E - ((p : ℤ_[p]) ^ v) ^ 2 * (p : ℤ_[p]) ^ 2 * (b + h) * e1 + ((p : ℤ_[p]) ^ v) ^ 2 * (p : ℤ_[p]) ^ 2 * (A + b + h) * e2 -
    ((p : ℤ_[p]) ^ v) ^ 2 * (p : ℤ_[p]) ^ 2 * k (1 + x2) * e7 - ((p : ℤ_[p]) ^ v) ^ 2 * h * (z - 1) * hr1 - ((p : ℤ_[p]) ^ v) ^ 2 * (b + h) * hr2 -
    ((p : ℤ_[p]) ^ v * h * (z - 1) * r1 + (b + h) * r2 * ((p : ℤ_[p]) ^ v * x2 + h * (μ⁻¹ : ℤ_[p]ˣ))) * e6
end ProPGrothendieck.MotivicMarkedExtensions.G
