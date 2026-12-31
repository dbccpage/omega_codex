import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.LargeCoordinate
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

theorem pow_pow_two_mul_eq_self₃ {R : Type} [Monoid R] {c : R} {l : ℕ} (h : c ^ l ^ 2 = c) (f : ℕ) : c ^ l ^ (2 * f) = c := by
  rw [pow_mul]
  induction f with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, h]

theorem coords_unique₃ {F : Type} [Field F] {lam : F} {p : Pt lam} {x y x' y' : F} (h : HasAffineCoordinates₂ p x y) (h' : HasAffineCoordinates₂ p x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨hn', h2⟩ := h'
  simp only [Point.some.injEq] at h2
  exact ⟨h2.1, h2.2⟩

section T
variable {l : ℕ} [Fact l.Prime]

theorem norm_eq_one_of_norm_sub_lt_one₄ {a b : ℂ_[l]} (hb : ‖b‖ = 1) (hab : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have e : a = b + (a - b) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hb]; exact hab.ne'), hb]
  exact max_eq_left hab.le

theorem norm_one_add_eq_one_of_lt_one {a : ℂ_[l]} (ha : ‖a‖ < 1) : ‖1 + a‖ = 1 :=
  norm_eq_one_of_norm_sub_lt_one₄ norm_one (by rwa [add_sub_cancel_left])

theorem norm_one_add_mul_sq_eq_one₂ {c α : ℂ_[l]} (hc : ‖c‖ ≤ 1) (hα : ‖α‖ < 1) : ‖1 + c * α ^ 2‖ = 1 := by
  refine norm_one_add_eq_one_of_lt_one (lt_of_le_of_lt ?_ (pow_lt_one₀ (norm_nonneg α) hα two_ne_zero))
  rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) hc

theorem norm_one_add_sq_mul_add_mul_cube_eq_one {c y α : ℂ_[l]} (hc : ‖c‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hα : ‖α‖ < 1) : ‖1 + α ^ 2 * c + y * α ^ 3‖ = 1 := by
  rw [add_assoc]
  refine norm_one_add_eq_one_of_lt_one (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_))
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hc) (pow_lt_one₀ (norm_nonneg α) hα two_ne_zero)
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hy) (pow_lt_one₀ (norm_nonneg α) hα (by norm_num))

theorem isApproxFrobeniusPower_chordParameter {m : ℕ} {ρ : ℝ} {la : ℂ_[l]} (hl : ‖(l : ℂ_[l])‖ ≤ ρ) (hq : Odd (l ^ m)) (hρ0 : 0 ≤ ρ)
    (hlaq : la ^ l ^ m = la) (hla : ‖la‖ ≤ 1) {α α' x₀ x₀' x₁ x₁' y₁ y₁' : ℂ_[l]} (hα : IsApproxFrobeniusPower m ρ α α')
    (h0 : IsApproxFrobeniusPower m ρ x₀ x₀') (h1 : IsApproxFrobeniusPower m ρ x₁ x₁') (hy : IsApproxFrobeniusPower m ρ y₁ y₁') (hα1 : ‖α‖ < 1)
    (hα1' : ‖α'‖ < 1) :
    IsApproxFrobeniusPower m ρ (α * (1 + (1 + la - x₁ - x₀) * α ^ 2) / (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3))
      (α' * (1 + (1 + la - x₁' - x₀') * α' ^ 2) / (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀') + y₁' * α' ^ 3)) := by
  have c1 : IsApproxFrobeniusPower m ρ (1 : ℂ_[l]) 1 := isApproxFrobeniusPower_const hρ0 norm_one.le (one_pow _)
  have class_add : IsApproxFrobeniusPower m ρ la la := isApproxFrobeniusPower_const hρ0 hla hlaq
  have hc := isApproxFrobeniusPower_sub hl hq (isApproxFrobeniusPower_sub hl hq (isApproxFrobeniusPower_add hl c1 class_add) h1) h0
  have hc2 : IsApproxFrobeniusPower m ρ (1 + la - 2 * x₁ - x₀) (1 + la - 2 * x₁' - x₀') := by
    rw [show 1 + la - 2 * x₁ - x₀ = 1 + la - x₁ - x₁ - x₀ by ring, show 1 + la - 2 * x₁' - x₀' = 1 + la - x₁' - x₁' - x₀' by ring]
    exact isApproxFrobeniusPower_sub hl hq (isApproxFrobeniusPower_sub hl hq (isApproxFrobeniusPower_sub hl hq (isApproxFrobeniusPower_add hl c1 class_add) h1) h1) h0
  have hα2 : IsApproxFrobeniusPower m ρ (α ^ 2) (α' ^ 2) := by rw [sq, sq]; exact isApproxFrobeniusPower_mul hα hα
  have hα3 : IsApproxFrobeniusPower m ρ (α ^ 3) (α' ^ 3) := by rw [pow_succ, pow_succ]; exact isApproxFrobeniusPower_mul hα2 hα
  have hN := isApproxFrobeniusPower_add hl c1 (isApproxFrobeniusPower_mul hc hα2)
  have hDn := isApproxFrobeniusPower_add hl (isApproxFrobeniusPower_add hl c1 (isApproxFrobeniusPower_mul hα2 hc2)) (isApproxFrobeniusPower_mul hy hα3)
  exact isApproxFrobeniusPower_div (isApproxFrobeniusPower_mul hα hN) hDn (norm_one_add_sq_mul_add_mul_cube_eq_one hc2.1 hy.1 hα1) (norm_one_add_sq_mul_add_mul_cube_eq_one hc2.2.1 hy.2.1 hα1')
end T

end PadicSections.G.LocalCurveModels
