import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity

noncomputable section

open Classical

namespace PadicSections.G.AdditiveCharacterUnits

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem coe_toMul_character_add (T : ThetaVarietyData K Ω) (η : T.M →+ Additive Ωˣ) (X Y : T.M) :
    ((Additive.toMul (η (X + Y)) : Ωˣ) : Ω) =
      ((Additive.toMul (η X) : Ωˣ) : Ω) * ((Additive.toMul (η Y) : Ωˣ) : Ω) := by
  simp only [map_add, toMul_add, Units.val_mul]

theorem nsmul_mem_lattice_of_twist_eq_translate {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hp : p.Prime) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (n : ℕ) (t : T.M)
    (η : T.M →+ Additive Ωˣ) (b : Ω)
    (hb : ∀ X, ((Additive.toMul (η X) : Ωˣ) : Ω) * T.ϑ X = b * T.ϑ (X + n • t)) :
    n • t ∈ T.Λ ∧ ∀ X, ((Additive.toMul (η X) : Ωˣ) : Ω) = T.χx (n • t) X := by
  set u : T.M → Ω := fun X => ((Additive.toMul (η X) : Ωˣ) : Ω) with hu
  have hu0 : ∀ X, u X ≠ 0 := fun X => Units.ne_zero _
  have hp1 : ∀ m ∈ ({1, -1} : Finset ℤ), ¬ (p : ℤ) ∣ m := by
    intro m hm hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hm with rfl | rfl
      · exact hd
      · exact (dvd_neg).1 hd
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨A0, -, hA0⟩ := hT.o11 {0} {1, -1} hp1
  have hA0' : T.ϑ A0 ≠ 0 := by
    have := hA0 0 (by simp) 1 (by simp)
    simpa using this
  have hb0 : b ≠ 0 := by
    intro h0
    have := hb A0
    rw [h0, zero_mul] at this
    exact mul_ne_zero (hu0 A0) hA0' this
  have hz : ∀ X, T.ϑ (X + n • t) = 0 ↔ T.ϑ X = 0 := by
    intro X
    constructor
    · intro h0
      have := hb X
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hu0 X)
    · intro h0
      have := hb X
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hb0
  have hΛ : n • t ∈ T.Λ := hT.o9 _ hz
  refine ⟨hΛ, ?_⟩
  set κ : Ω := b * T.cx (n • t) with hκ
  have key : ∀ X, T.ϑ X ≠ 0 → u X = κ * T.χx (n • t) X := by
    intro X hX
    have e := hb X
    rw [theta_add (T := T) hT hΛ X] at e
    apply mul_right_cancel₀ hX
    rw [e, hκ]
    ring
  intro X
  obtain ⟨A1, -, hA1⟩ := hT.o11 {0, X} {1, -1} hp1
  have e1 : T.ϑ A1 ≠ 0 := by simpa using hA1 0 (by simp) 1 (by simp)
  have e2 : T.ϑ (-A1) ≠ 0 := by simpa using hA1 0 (by simp) (-1) (by simp)
  have e3 : T.ϑ (X + A1) ≠ 0 := by simpa using hA1 X (by simp) 1 (by simp)
  have k1 := key _ e1
  have k2 := key _ e2
  have k3 := key _ e3
  have hχ0 : ∀ Y, T.χx (n • t) Y ≠ 0 := fun Y => chi_ne_zero T _ Y
  have hsq : κ * κ = 1 := by
    have h0 : u A1 * u (-A1) = 1 := by
      rw [hu]; dsimp only
      rw [← coe_toMul_character_add T η, add_neg_cancel]; simp
    have hc0 : T.χx (n • t) A1 * T.χx (n • t) (-A1) = 1 := by
      rw [← chi_add_right T hΛ, add_neg_cancel]
      simp [ThetaVarietyData.χx, hΛ, ThetaVarietyData.χv]
    rw [k1, k2] at h0
    calc κ * κ = κ * T.χx (n • t) A1 * (κ * T.χx (n • t) (-A1)) := by
            rw [show κ * T.χx (n • t) A1 * (κ * T.χx (n • t) (-A1)) =
              κ * κ * (T.χx (n • t) A1 * T.χx (n • t) (-A1)) by ring, hc0, mul_one]
      _ = 1 := h0
  have hk0 : κ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
  have h3 : u X * u A1 = κ * (T.χx (n • t) X * T.χx (n • t) A1) := by
    rw [hu]; dsimp only
    rw [← coe_toMul_character_add T η, ← chi_add_right T hΛ]
    exact k3
  rw [k1] at h3
  have : u X * (κ * T.χx (n • t) A1) = T.χx (n • t) X * (κ * T.χx (n • t) A1) := by
    rw [h3]; ring
  exact mul_right_cancel₀ (mul_ne_zero hk0 (hχ0 A1)) this

end PadicSections.G.AdditiveCharacterUnits
