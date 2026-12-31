import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.CyclicStep
import Mathlib.NumberTheory.Padics.RingHoms

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
variable {Γ : Type} [Group Γ] {p : ℕ} [hp : Fact p.Prime]

def adm_B (η : Γ →* ℤ_[p]) (a : ℤ_[p]) : Subgroup Γ where
  carrier := {σ | a ∣ η σ - 1}
  one_mem' := by simp
  mul_mem' := fun {σ τ} hσ hτ => by
    show a ∣ η (σ * τ) - 1
    have e : η (σ * τ) - 1 = η σ * (η τ - 1) + (η σ - 1) := by rw [map_mul]; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left hτ _) hσ
  inv_mem' := fun {σ} hσ => by
    show a ∣ η σ⁻¹ - 1
    have h : η σ⁻¹ * η σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e : η σ⁻¹ - 1 = -η σ⁻¹ * (η σ - 1) := by linear_combination h
    rw [e]
    exact Dvd.dvd.mul_left hσ _

theorem adm_B_mem {η : Γ →* ℤ_[p]} {a : ℤ_[p]} {σ : Γ} : σ ∈ adm_B η a ↔ a ∣ η σ - 1 := Iff.rfl

theorem adm_B_normal (η : Γ →* ℤ_[p]) (a : ℤ_[p]) : (adm_B η a).Normal := ⟨fun τ hτ g => by
  have h : η g * η g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e : η (g * τ * g⁻¹) = η τ := by
    rw [map_mul, map_mul]; linear_combination η τ * h
  rw [adm_B_mem, e]
  exact hτ⟩

theorem adm_dvd_of_norm {a x : ℤ_[p]} (ha : a ≠ 0) (h : ‖x‖ ≤ ‖a‖) : a ∣ x := by
  have ha' : (a : ℚ_[p]) ≠ 0 := fun h0 => ha (PadicInt.coe_eq_zero.1 h0)
  refine ⟨⟨(x : ℚ_[p]) / a, ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  · show (x : ℚ_[p]) = a * ((x : ℚ_[p]) / a)
    field_simp

theorem adm_norm_of_dvd {a x : ℤ_[p]} (h : a ∣ x) : ‖x‖ ≤ ‖a‖ := by
  obtain ⟨y, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one y)

theorem adm_binom (t : ℤ_[p]) (k : ℕ) : ∃ r : ℤ_[p], (1 + t) ^ k = 1 + k * t + t ^ 2 * r := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨k + r + t * r, by rw [pow_succ, hr]; push_cast; ring⟩

theorem adm_pow_unit {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ 2 ∣ u - 1) :
    ∃ v : ℤ_[p], IsUnit v ∧ u ^ p - 1 = p * (u - 1) * v := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨r, hr⟩ := adm_binom (u - 1) p
  rw [add_sub_cancel] at hr
  refine ⟨1 + p * (s * r), ?_, ?_⟩
  · by_contra hv
    have h1 := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 hv)
    exact PadicInt.prime_p.not_dvd_one ((dvd_add_left (dvd_mul_right _ _)).1 h1)
  · rw [hr]
    linear_combination (u - 1) * r * hs

theorem adm_pow_ne {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ 2 ∣ u - 1) (h0 : u - 1 ≠ 0) (n : ℕ) :
    u ^ p ^ n - 1 ≠ 0 := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    obtain ⟨v, hv, e⟩ := adm_pow_unit (u := u ^ p ^ n) (h.trans (sub_one_dvd_pow_sub_one u _))
    rw [pow_succ, pow_mul, e]
    exact mul_ne_zero (mul_ne_zero PadicInt.prime_p.ne_zero ih) hv.ne_zero

theorem adm_B_cos (η : Γ →* ℤ_[p]) {δ : Γ} (h : (p : ℤ_[p]) ^ 2 ∣ η δ - 1) :
    adm_Cos δ (adm_B η (η δ - 1)) (adm_B η (η δ ^ p - 1)) := by
  intro σ hσ
  obtain ⟨z, hz⟩ := adm_B_mem.1 hσ
  obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.norm_sub_zmodRepr_lt_one z)
  obtain ⟨v, hv, e⟩ := adm_pow_unit h
  obtain ⟨s, hs⟩ := h
  obtain ⟨r, hr⟩ := adm_binom (η δ - 1) z.zmodRepr
  rw [add_sub_cancel] at hr
  refine ⟨z.zmodRepr, (δ ^ z.zmodRepr)⁻¹ * σ, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [adm_B_mem, e, hv.mul_right_dvd, map_mul]
  have h1 : η (δ ^ z.zmodRepr)⁻¹ * η δ ^ z.zmodRepr = 1 := by
    rw [← map_pow, ← map_mul, inv_mul_cancel, map_one]
  refine ⟨η (δ ^ z.zmodRepr)⁻¹ * (y - p * s * r), ?_⟩
  generalize η (δ ^ z.zmodRepr)⁻¹ = w at h1 ⊢
  generalize η δ ^ z.zmodRepr = b at h1 hr
  linear_combination h1 + w * hz - w * hr + w * (η δ - 1) * hy - w * (η δ - 1) * r * hs

end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
