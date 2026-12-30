import Mathlib

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure normalisedCyclicCharacter (G : Type) [Group G] (U : Subgroup G) where
  χ : G → ZMod p
  x : G
  hmul : ∀ g h : G, χ (g * h) = χ g + χ h
  hker : ∀ g : G, g ∈ U ↔ χ g = 0
  hx : χ x = 1

variable {p} {G : Type} [Group G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)

theorem cyclicCharacter_one : F.χ 1 = 0 := by
  have h := F.hmul 1 1
  simp only [mul_one] at h
  linear_combination -h

theorem cyclicCharacter_inv (g : G) : F.χ g⁻¹ = - F.χ g := by
  have h := F.hmul g⁻¹ g
  rw [inv_mul_cancel, cyclicCharacter_one] at h
  linear_combination -h

theorem cyclicCharacter_pow_generator (n : ℕ) : F.χ (F.x ^ n) = n := by
  induction n with
  | zero => simp [cyclicCharacter_one]
  | succ n ih => rw [pow_succ, F.hmul, ih, F.hx]; push_cast; ring

def characterPowerSection (q : ZMod p) : G := F.x ^ q.val

theorem χ_s (q : ZMod p) : F.χ (characterPowerSection F q) = q := by
  rw [characterPowerSection, cyclicCharacter_pow_generator, ZMod.natCast_zmod_val]

theorem characterPowerSection_conj_mem (g : G) (q : ZMod p) : (characterPowerSection F (q + F.χ g))⁻¹ * g * characterPowerSection F q ∈ U := by
  rw [F.hker, F.hmul, F.hmul, cyclicCharacter_inv, χ_s, χ_s]; ring

def sectionCocycle (g : G) (q : ZMod p) : U := ⟨(characterPowerSection F (q + F.χ g))⁻¹ * g * characterPowerSection F q, characterPowerSection_conj_mem F g q⟩

theorem sectionCocycle_mul₂ (g h : G) (q : ZMod p) :
    sectionCocycle F (g * h) q = sectionCocycle F g (q + F.χ h) * sectionCocycle F h q := by
  apply Subtype.ext
  simp only [sectionCocycle, Subgroup.coe_mul]
  have : q + F.χ (g * h) = q + F.χ h + F.χ g := by rw [F.hmul]; ring
  rw [this]; group

theorem sectionCocycle_one (q : ZMod p) : sectionCocycle F 1 q = 1 := by
  apply Subtype.ext
  simp [sectionCocycle, cyclicCharacter_one]

theorem χ_U (g : G) (hg : g ∈ U) : F.χ g = 0 := (F.hker g).1 hg

theorem coe_sectionCocycle_of_mem (g : G) (hg : g ∈ U) (q : ZMod p) :
    (sectionCocycle F g q : G) = (characterPowerSection F q)⁻¹ * g * characterPowerSection F q := by
  simp [sectionCocycle, χ_U F g hg]

theorem normal_of_normalisedCyclicCharacter (F : normalisedCyclicCharacter p G U) : U.Normal := by
  constructor
  intro n hn g
  rw [F.hker] at hn ⊢
  rw [F.hmul, F.hmul, cyclicCharacter_inv, hn]; ring

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
