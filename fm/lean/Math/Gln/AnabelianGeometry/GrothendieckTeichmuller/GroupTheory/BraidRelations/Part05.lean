import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

variable {G H : Type} [Group G] [Group H]

def fullTwistTwoLetters (a b : G) : G := a * a * (b * (a * a) * b)

theorem om_three_eq_fullTwistTwoLetters (σ : ℕ → G) : om σ 3 = fullTwistTwoLetters (σ 0) (σ 1) := by simp [om, yy, fullTwistTwoLetters]
theorem a4_om' (σ : ℕ → G) : om σ 2 = σ 0 ^ 2 := by simp [om, yy, pow_two]

theorem fullTwistTwoLetters_eq_halfTwist_sq {a b : G} (h : a * b * a = b * a * b) : fullTwistTwoLetters a b = (a * b * a) * (a * b * a) :=
  calc fullTwistTwoLetters a b = a * (a * b * a) * a * b := by simp only [fullTwistTwoLetters, mul_assoc]
    _ = a * (b * a * b) * a * b := by rw [h]
    _ = a * b * a * (b * a * b) := by simp only [mul_assoc]
    _ = _ := by rw [← h]

theorem fullTwistTwoLetters_swap {a b : G} (h : a * b * a = b * a * b) : fullTwistTwoLetters b a = fullTwistTwoLetters a b := by
  rw [fullTwistTwoLetters_eq_halfTwist_sq h, fullTwistTwoLetters_eq_halfTwist_sq h.symm, h]

theorem commute_left_fullTwistTwoLetters {a b : G} (h : a * b * a = b * a * b) : Commute a (fullTwistTwoLetters a b) := by
  rw [fullTwistTwoLetters_eq_halfTwist_sq h]
  calc a * ((a * b * a) * (a * b * a)) = a * ((b * a * b) * (a * b * a)) := by rw [← h]
    _ = (a * b * a) * (b * a * b) * a := by simp only [mul_assoc]
    _ = _ := by rw [← h]

theorem commute_right_fullTwistTwoLetters {a b : G} (h : a * b * a = b * a * b) : Commute b (fullTwistTwoLetters a b) := by
  rw [← fullTwistTwoLetters_swap h]; exact commute_left_fullTwistTwoLetters h.symm

theorem conj_fullTwistTwoLetters (t a b : G) : t * fullTwistTwoLetters a b * t⁻¹ = fullTwistTwoLetters (t * a * t⁻¹) (t * b * t⁻¹) := by
  simp only [fullTwistTwoLetters]; group

theorem braid_conj_eq_inv_conj {b c : G} (h : b * c * b = c * b * c) : c * b * c⁻¹ = b⁻¹ * c * b :=
  calc c * b * c⁻¹ = b⁻¹ * (b * c * b) * c⁻¹ := by group
    _ = _ := by rw [h]; group

theorem braid_conj_sq_eq_inv_conj_sq {b c : G} (h : b * c * b = c * b * c) : c * b ^ 2 * c⁻¹ = b⁻¹ * c ^ 2 * b :=
  calc c * b ^ 2 * c⁻¹ = (c * b * c⁻¹) * (c * b * c⁻¹) := by rw [pow_two]; group
    _ = _ := by rw [braid_conj_eq_inv_conj h, pow_two]; group

theorem exists_conj_swap_braid_generators {a b c : G} (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : Commute a c) : ∃ t : G, t * a * t⁻¹ = c ∧ t * b * t⁻¹ = b ∧ t * c * t⁻¹ = a := by
  refine ⟨a * b * c * a * b * a, ?_, ?_, ?_⟩ <;> rw [mul_inv_eq_iff_eq_mul]
  · calc _ = a * b * c * (a * b * a) * a := by simp only [mul_assoc]
      _ = a * (b * c * b) * a * b * a := by rw [hab]; simp only [mul_assoc]
      _ = (a * c) * b * c * a * b * a := by rw [hbc]; simp only [mul_assoc]
      _ = _ := by rw [hac.eq]; simp only [mul_assoc]
  · calc _ = a * b * (c * a) * (b * a * b) := by simp only [mul_assoc]
      _ = (a * b * a) * (c * (a * (b * a))) := by rw [← hab, ← hac.eq]; simp only [mul_assoc]
      _ = _ := by rw [hab]; simp only [mul_assoc]
  · calc _ = a * b * (c * a) * b * (a * c) := by simp only [mul_assoc]
      _ = a * b * (a * c) * b * (c * a) := by rw [hac.eq]
      _ = a * b * a * (c * b * c) * a := by simp only [mul_assoc]
      _ = a * (b * a * b) * c * b * a := by rw [← hbc]; simp only [mul_assoc]
      _ = a * a * b * (a * c) * b * a := by rw [← hab]; simp only [mul_assoc]
      _ = _ := by rw [hac.eq]; simp only [mul_assoc]

theorem a4_vals {a b c : G} {x y : H} (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : Commute a c) (S : Subgroup (G × H)) (ha : (a, x) ∈ S) (hb : (b, y) ∈ S)
    (hc : (c ^ 2, 1) ∈ S) (h1 : fullTwistTwoLetters x y = 1) :
    (a ^ 2, x ^ 2) ∈ S ∧ (fullTwistTwoLetters a b, 1) ∈ S ∧ (b ^ 2, y ^ 2) ∈ S ∧ (fullTwistTwoLetters b c, y ^ 2) ∈ S ∧
      (c * fullTwistTwoLetters a b * c⁻¹, x ^ 2) ∈ S ∧ (c * b ^ 2 * c⁻¹, 1) ∈ S := by
  have h2 : (c * b ^ 2 * c⁻¹, 1) ∈ S := by
    rw [braid_conj_sq_eq_inv_conj_sq hbc]
    simpa using S.mul_mem (S.mul_mem (S.inv_mem hb) hc) hb
  refine ⟨S.pow_mem ha 2, ?_, S.pow_mem hb 2, ?_, ?_, h2⟩
  · rw [← h1]
    exact S.mul_mem (S.mul_mem ha ha) (S.mul_mem (S.mul_mem hb (S.mul_mem ha ha)) hb)
  · have := S.mul_mem (S.mul_mem (S.pow_mem hb 2) h2) hc
    convert this using 1
    simp [fullTwistTwoLetters, pow_two, mul_assoc]
  · have := S.mul_mem (S.mul_mem (S.mul_mem ha h2) ha) h2
    convert this using 1
    refine Prod.ext ?_ (by simp [pow_two])
    have e : fullTwistTwoLetters a b = a * b ^ 2 * a * b ^ 2 := by
      calc fullTwistTwoLetters a b = a * (a * (b * a ^ 2 * b⁻¹)) * b ^ 2 := by simp [fullTwistTwoLetters, pow_two, mul_assoc]
        _ = _ := by rw [braid_conj_sq_eq_inv_conj_sq hab]; group
    have e2 : c * a * c⁻¹ = a := hac.symm.mul_inv_cancel
    show _ = a * (c * b ^ 2 * c⁻¹) * a * (c * b ^ 2 * c⁻¹)
    rw [e]
    conv_rhs => rw [← e2]
    group

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
