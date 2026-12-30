import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.TeichmullerRoot
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) {B : Type} [Field B] [CharP B l]
  (sh : B →*₀ ℂ_[l]) (hadd : ∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖)
  (hp : Function.Surjective fun a : B => a ^ l)
  (hsys : ∀ ξ : ℕ → ℂ_[l], (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n)

def TeichmullerRootOver (x : κ) : B := Classical.choose (exists_teichmuller_root b sh hp hsys x)

theorem teichmullerRootOver_spec (x : κ) : IsTeichmullerRootOver b sh x (TeichmullerRootOver b sh hp hsys x) :=
  Classical.choose_spec (exists_teichmuller_root b sh hp hsys x)

theorem norm_add_add_lt_one {a c d : ℂ_[l]} (ha : ‖a‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) : ‖a + c + d‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hc)) hd)

def ResidueFieldToTilt : κ →+* B where
  toFun := TeichmullerRootOver b sh hp hsys
  map_one' := teichmuller_root_unique b sh hp hsys (teichmullerRootOver_spec b sh hp hsys 1) ⟨isPowerPeriodic_one (l := l), fun c hc => by
      rw [map_one]
      have := norm_sub_lt_one_of_reduction_eq b (c := 1) (c' := c) (by rw [map_one, hc])
      simpa using this⟩
  map_zero' := teichmuller_root_unique b sh hp hsys (teichmullerRootOver_spec b sh hp hsys 0) ⟨isPowerPeriodic_zero (l := l), fun c hc => by
      rw [map_zero, zero_sub, norm_neg]; exact norm_lt_one_of_residue_eq_zero₄ b c hc⟩
  map_mul' := fun x y => by
    have hu := teichmullerRootOver_spec b sh hp hsys x
    have hv := teichmullerRootOver_spec b sh hp hsys y
    apply teichmuller_root_unique b sh hp hsys (teichmullerRootOver_spec b sh hp hsys (x * y))
    refine ⟨isPowerPeriodic_mul hu.1 hv.1, fun c hc => ?_⟩
    obtain ⟨cx, hcx⟩ := b.ok.2.1 x
    obtain ⟨cy, hcy⟩ := b.ok.2.1 y
    set u := TeichmullerRootOver b sh hp hsys x
    set v := TeichmullerRootOver b sh hp hsys y
    have ej : b.j ((cx * cy : b.O) : Ω) = b.j cx * b.j cy := by simp
    have e : sh (u * v) - b.j c = sh u * (sh v - b.j cy) + (sh u - b.j cx) * b.j cy + (b.j ((cx * cy : b.O) : Ω) - b.j c) := by
      rw [ej, map_mul]; ring
    rw [e]
    apply norm_add_add_lt_one
    · rw [norm_mul]
      calc _ ≤ 1 * ‖sh v - b.j cy‖ := mul_le_mul_of_nonneg_right (norm_sharp_le_one_of_isPowerPeriodic sh hu.1) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hv.2 cy hcy
    · rw [norm_mul]
      calc _ ≤ ‖sh u - b.j cx‖ * 1 := mul_le_mul_of_nonneg_left (norm_j_le_one b cy) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hu.2 cx hcx
    · exact norm_sub_lt_one_of_reduction_eq b (by rw [map_mul, hcx, hcy, hc])
  map_add' := fun x y => by
    have hu := teichmullerRootOver_spec b sh hp hsys x
    have hv := teichmullerRootOver_spec b sh hp hsys y
    apply teichmuller_root_unique b sh hp hsys (teichmullerRootOver_spec b sh hp hsys (x + y))
    refine ⟨isPowerPeriodic_add hu.1 hv.1, fun c hc => ?_⟩
    obtain ⟨cx, hcx⟩ := b.ok.2.1 x
    obtain ⟨cy, hcy⟩ := b.ok.2.1 y
    set u := TeichmullerRootOver b sh hp hsys x
    set v := TeichmullerRootOver b sh hp hsys y
    have ej : b.j ((cx + cy : b.O) : Ω) = b.j cx + b.j cy := by simp
    have e : sh (u + v) - b.j c = (sh (u + v) - sh u - sh v) + ((sh u - b.j cx) + (sh v - b.j cy)) + (b.j ((cx + cy : b.O) : Ω) - b.j c) := by
      rw [ej]; ring
    rw [e]
    apply norm_add_add_lt_one
    · have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
      calc _ ≤ (l : ℝ)⁻¹ * max ‖sh u‖ ‖sh v‖ := hadd u v
        _ ≤ (l : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (max_le (norm_sharp_le_one_of_isPowerPeriodic sh hu.1) (norm_sharp_le_one_of_isPowerPeriodic sh hv.1)) (inv_nonneg.mpr (by linarith))
        _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hl
    · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hu.2 cx hcx) (hv.2 cy hcy))
    · exact norm_sub_lt_one_of_reduction_eq b (by rw [map_add, hcx, hcy, hc])
end
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) {B : Type} [Field B] [CharP B l]
  (sh : B →*₀ ℂ_[l]) (hadd : ∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖)
  (hp : Function.Surjective fun a : B => a ^ l)
  (hsys : ∀ ξ : ℕ → ℂ_[l], (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n)

theorem sharp_residueFieldToTilt_teichmuller (c : b.O) : ‖sh (ResidueFieldToTilt b sh hadd hp hsys (b.r c)) - b.j c‖ < 1 ∧
    ∀ n : ℕ, c ^ (n + 2) = c → ¬ l ∣ n + 1 → sh (ResidueFieldToTilt b sh hadd hp hsys (b.r c)) = b.j c := by
  have hs := teichmullerRootOver_spec b sh hp hsys (b.r c)
  have h1 : ‖sh (ResidueFieldToTilt b sh hadd hp hsys (b.r c)) - b.j c‖ < 1 := hs.2 c rfl
  refine ⟨h1, fun n hn hl => ?_⟩
  have hj : b.j (c : Ω) ^ (n + 2) = b.j c := by
    rw [← map_pow]; congr 1; exact congrArg Subtype.val hn
  exact eq_of_isPowerPeriodic_of_norm_sub_lt_one (Fact.out : l.Prime).one_lt (padicComplex_norm_prime_lt_one₈ (l := l)) (isPowerPeriodic_map sh hs.1)
    (isTeichmuller_of_pow_eq_self hj hl) h1
end
end PadicSections.G.LocalCurveModels
