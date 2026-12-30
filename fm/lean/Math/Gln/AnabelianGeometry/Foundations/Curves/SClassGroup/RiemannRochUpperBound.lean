import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Main
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochZeroDivisor
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochAddPlace

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisor_deg_add₁₅ (A B : HDiv ka K) : HDiv.deg (A + B) = HDiv.deg A + HDiv.deg B :=
  (degHom ka K).map_add A B

theorem divisor_deg_single₈ (V : HPlace ka K) (b : ℤ) :
    HDiv.deg (Finsupp.single V b : HDiv ka K) = b * V.deg := by
  simp [HDiv.deg, Finsupp.sum_single_index]

theorem divisor_deg_nsmul₃ (N : ℕ) (A : HDiv ka K) : HDiv.deg (N • A) = N * HDiv.deg A := by
  show degHom ka K (N • A) = N * degHom ka K A
  rw [map_nsmul, nsmul_eq_mul]

theorem finrank_riemannRochSpace_add_nsmul_single_le (hF : IsFunField ka K) (hfd : ∀ D : HDiv ka K, FiniteDimensional ka (LSp D))
    (V : HPlace ka K) : ∀ (c : ℕ) (B : HDiv ka K),
    Module.finrank ka (LSp (B + c • Finsupp.single V (1 : ℤ))) ≤
      Module.finrank ka (LSp B) + c * V.deg := by
  intro c
  induction c with
  | zero => intro B; rw [zero_smul, add_zero]; simp
  | succ c ih =>
    intro B
    have e : B + (c + 1) • Finsupp.single V (1 : ℤ) =
        (B + c • Finsupp.single V (1 : ℤ)) + Finsupp.single V (1 : ℤ) := by
      rw [add_smul, one_smul, add_assoc]
    rw [e]
    have := hfd (B + c • Finsupp.single V (1 : ℤ))
    have := hfd (B + c • Finsupp.single V (1 : ℤ) + Finsupp.single V (1 : ℤ))
    have h1 := finrank_riemannRoch_add_place_le hF (B + c • Finsupp.single V (1 : ℤ)) V
    have h2 := ih B
    nlinarith

theorem finrank_riemannRochSpace_le_deg_add_one₂ (hF : IsFunField ka K) (hfd : ∀ D : HDiv ka K, FiniteDimensional ka (LSp D))
    (A : HDiv ka K) (hA : 0 ≤ A) : (Module.finrank ka (LSp A) : ℤ) ≤ A.deg + 1 := by
  classical
  induction A using Finsupp.induction with
  | zero =>
    have := finrank_riemannRochSpace_zero_le_one hF
    have e : (0 : HDiv ka K).deg = 0 := by simp [HDiv.deg]
    rw [e]; exact_mod_cast (by omega : Module.finrank ka (LSp (0 : HDiv ka K)) ≤ 0 + 1)
  | single_add a b f ha hb ih =>
    rw [Finsupp.le_def] at hA
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 ha
    have hb0 : 0 ≤ b := by
      have := hA a; simpa [hfa] using this
    have hf0 : 0 ≤ f := by
      rw [Finsupp.le_def]; intro W
      by_cases hW : W = a
      · rw [hW, hfa]; simp
      · have := hA W; simpa [Finsupp.single_apply, Ne.symm hW] using this
    have h1 := ih hf0
    have e : Finsupp.single a b + f = f + b.toNat • Finsupp.single a (1 : ℤ) := by
      rw [add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hb0]
    have h2 := finrank_riemannRochSpace_add_nsmul_single_le hF hfd a b.toNat f
    rw [e] at ⊢
    rw [divisor_deg_add₁₅, divisor_deg_nsmul₃, divisor_deg_single₈]
    have h2' : (Module.finrank ka (LSp (f + b.toNat • Finsupp.single a (1 : ℤ))) : ℤ) ≤
        Module.finrank ka (LSp f) + (b.toNat : ℤ) * a.deg := by exact_mod_cast h2
    rw [one_mul]
    linarith

end G
end PadicSections
