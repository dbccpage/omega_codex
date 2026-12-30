import Gln.GaussianModel.AllRanks.TestFunctions.Defs

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸

variable {n N M : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}

namespace Scalar

def weight (x : Fin n → 𝔸) : ℝ := (1 + ‖real x‖) ^ (-(n + 1 / 2 : ℝ))

theorem weight_pos (x : Fin n → 𝔸) : 0 < weight x := by unfold weight; positivity

theorem weight_le_one (x : Fin n → 𝔸) : weight x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.2 (by positivity))

@[simp] theorem weight_neg (x : Fin n → 𝔸) : weight (-x) = weight x := by simp [weight]

theorem inv_weight_le (x : Fin n → 𝔸) : (weight x)⁻¹ ≤ (1 + ‖real x‖) ^ (n + 1) := by
  rw [weight, Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)

theorem weight_mul_le (x y : Fin n → 𝔸) : weight x * weight y ≤ weight (x + y) := by
  rw [weight, weight, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  rw [map_add]; nlinarith [norm_add_le (real x) (real y), mul_nonneg (norm_nonneg (real x)) (norm_nonneg (real y))]

variable (n) in
def box (R : ℝ) (N : ℕ) : Set (Fin n → 𝔸) := {x | ‖real x‖ ≤ R ∧ finite x ∈ lattice (Fin n) (N : ℚ)⁻¹}

def Lives (M : ℕ) (f : (Fin n → 𝔸) → E) : Prop := ∀ x, f x ≠ 0 → finite x ∈ lattice (Fin n) (M : ℚ)⁻¹

theorem lives {φ : Test (Fin n) E} (h : φ.level ∣ N) (z : N ≠ 0) : Lives N φ := fun _ => (Test.hasLevel_iff.2 ⟨z, h⟩).support

open Classical in
def Spread (f : (Fin n → 𝔸) → ℝ) (c : ℝ) : Prop := ∀ ⦃β : Type⦄ (s : Finset β) (m : β → ℝ) (x : β → Fin n → 𝔸), (∀ a, 0 ≤ m a) →
  (∀ R ≥ 1, ∀ N ≠ 0, ∑ a ∈ s with x a ∈ box n R N, m a ≤ (R * N) ^ n) → ∑ a ∈ s, m a * f (x a) ≤ c

end Scalar

open Scalar

namespace Test

private theorem div_weight_le (φ : Test (Fin n) E) (x) : ‖φ x‖ / weight x ≤ φ.seminorm (n + 1) := by
  grw [div_eq_inv_mul, inv_weight_le, le_seminorm]

private theorem le_sup (φ : Test (Fin n) E) (x) : ‖φ x‖ / weight x ≤ ⨆ x, ‖φ x‖ / weight x := le_ciSup ⟨_, Set.forall_mem_range.2 (div_weight_le φ)⟩ x

def decay : Seminorm ℝ (Test (Fin n) E) := .ofSMulLE (fun φ => ⨆ x, ‖φ x‖ / weight x) (by simp)
  (fun φ ψ => ciSup_le fun x => by have := weight_pos x; grw [← le_sup φ x, ← le_sup ψ x, ← add_div, ← norm_add_le, add_apply])
  fun c φ => ciSup_le fun x => by grw [← le_sup φ x, smul_apply, norm_smul, mul_div]

theorem norm_le_decay (φ : Test (Fin n) E) (x) : ‖φ x‖ ≤ decay φ * weight x := (div_le_iff₀ (weight_pos x)).1 (le_sup φ x)

theorem decay_le {φ : Test (Fin n) E} (h : ∀ x, ‖φ x‖ ≤ c * weight x) : decay φ ≤ c := ciSup_le fun x => (div_le_iff₀ (weight_pos x)).2 (h x)

theorem decay_le_seminorm (φ : Test (Fin n) E) : decay φ ≤ φ.seminorm (n + 1) := ciSup_le (div_weight_le φ)

def hat : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℂ :=
  ⟨⟨fun φ => transform (toComplex φ), by simp⟩, fun c φ => (congrArg transform (toComplex.map_smul c φ)).trans (transform.map_smul (c : ℂ) (toComplex φ))⟩

theorem hat_eq (φ : Test (Fin n) ℝ) : hat φ = transform (toComplex φ) := rfl

def cheb : Seminorm ℝ (Test (Fin n) ℝ) := decay + decay.comp hat

theorem cheb_eq (φ : Test (Fin n) ℝ) : cheb φ = decay φ + decay (hat φ) := rfl

theorem decay_le_cheb (φ : Test (Fin n) ℝ) : decay φ ≤ cheb φ := by simp [cheb_eq]

theorem decay_hat_le (φ : Test (Fin n) ℝ) : decay (hat φ) ≤ cheb φ := by simp [cheb_eq]

end Test

structure IsChebyshev (C : ℝ) (h : Test (Fin n) ℝ → ℝ) : Prop where
  nonneg : 0 ≤ C
  sum_le {β : Type} (s : Finset β) (p : β → ℝ) (φ : β → Test (Fin n) ℝ) {M : ℕ} {c : ℝ} : M ≠ 0 → (∀ a ∈ s, 0 ≤ p a) → (∀ a ∈ s, Lives M (φ a)) →
    Spread (fun ξ => ∑ a ∈ s, p a * ‖Test.hat (φ a) ξ‖) c → ∑ a ∈ s, p a * h (φ a) ≤ C * M ^ (n + 1) * (∑ a ∈ s, p a * Test.decay (φ a) + c)

end Grand
