import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ChordParameterPower
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

section U
variable {l : ℕ} [Fact l.Prime]

theorem sqrt_eq_of_norm_sub_lt_one (hl2 : l ≠ 2) {y y' z : ℂ_[l]} (hy : ‖y‖ = 1) (hyy : ‖y' - y‖ < 1) (e : y ^ 2 = z) (e' : y' ^ 2 = z) :
    y' = y := by
  have hs := padicComplex_norm_add_eq_one_of_near hl2 hy hyy
  have hs0 : y' + y ≠ 0 := fun h => by rw [h, norm_zero] at hs; exact zero_ne_one hs
  have h3 : (y' - y) * (y' + y) = 0 := by linear_combination e' - e
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hs0

theorem isApproxFrobeniusPower_pow {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) {x : ℂ_[l]} (hx : ‖x‖ ≤ 1) : IsApproxFrobeniusPower m ρ x (x ^ l ^ m) :=
  ⟨hx, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx, by rw [sub_self, norm_zero]; exact hρ0⟩

theorem isApproxFrobeniusPower_legendreCubic {m : ℕ} {ρ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ ρ) (hq : Odd (l ^ m)) (hρ0 : 0 ≤ ρ) {la : ℂ_[l]}
    (hlaq : la ^ l ^ m = la) (hla : ‖la‖ ≤ 1) {x x' : ℂ_[l]} (hx : IsApproxFrobeniusPower m ρ x x') :
    IsApproxFrobeniusPower m ρ (x * (x - 1) * (x - la)) (x' * (x' - 1) * (x' - la)) :=
  isApproxFrobeniusPower_mul (isApproxFrobeniusPower_mul hx (isApproxFrobeniusPower_sub hl hq hx (isApproxFrobeniusPower_const hρ0 norm_one.le (one_pow _))))
    (isApproxFrobeniusPower_sub hl hq hx (isApproxFrobeniusPower_const hρ0 hla hlaq))

theorem exists_point_of_legendre_equation₂ {la : ℂ_[l]} (h2 : ‖(2 : ℂ_[l])‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) {x y : ℂ_[l]}
    (h : y ^ 2 = x * (x - 1) * (x - la)) : ∃ p : Pt la, HasAffineCoordinates₂ p x y := by
  have h2ne : (2 : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hla0 : la ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hla1' : la ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  exact ⟨_, ⟨legendre_nonsingular_of_equation₂ h2ne hla0 hla1' h, rfl⟩⟩

theorem exists_point_near_frobenius_power {m : ℕ} {ρ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ ρ) (hq : Odd (l ^ m)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h2 : ‖(2 : ℂ_[l])‖ = 1) {la : ℂ_[l]} (hlaq : la ^ l ^ m = la) (hla : ‖la‖ ≤ 1) {x y : ℂ_[l]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1)
    (e : y ^ 2 = x * (x - 1) * (x - la)) :
    ∃ y', y' ^ 2 = x ^ l ^ m * (x ^ l ^ m - 1) * (x ^ l ^ m - la) ∧ ‖y' - y ^ l ^ m‖ ≤ ρ ∧ ‖y'‖ = 1 := by
  have hyq : ‖y ^ l ^ m‖ = 1 := by rw [norm_pow, hy, one_pow]
  have hf := (isApproxFrobeniusPower_legendreCubic hl hq hρ0 hlaq hla (isApproxFrobeniusPower_pow (m := m) hρ0 hx)).2.2
  have e2 : (y ^ l ^ m) ^ 2 = (x * (x - 1) * (x - la)) ^ l ^ m := by rw [← e, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨y', hy', hyy⟩ := exists_sqrt_near_unit h2 hyq (show ‖x ^ l ^ m * (x ^ l ^ m - 1) * (x ^ l ^ m - la) - (y ^ l ^ m) ^ 2‖ ≤ ρ by
    rw [e2]; exact hf)
  exact ⟨y', hy', hyy, norm_eq_one_of_norm_sub_lt_one₄ hyq (lt_of_le_of_lt hyy hρ1)⟩

theorem isAwayFromConstantTerms_pow {f r : ℕ} {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (S : Sv P r) (x' : S.K)
    (hx' : ‖x'‖ ≤ 1) (hk : ∀ j n, S.C.co x' j n ∈ k.1) (e : Fin (r + 1) → ℕ) (hl : ‖(l : ℂ_[l])‖ ≤ ρ) (hq : Odd (l ^ (2 * f)))
    {x₀ : ℂ_[l]} (hO : IsAwayFromConstantTerms S x' e x₀) : IsAwayFromConstantTerms S x' e (x₀ ^ l ^ (2 * f)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hl
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  refine ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hO.1, fun j hj => ?_⟩
  have hc1 := norm_coeff_le_one_of_norm_le_one S.C hx' j 0
  have hcq : ‖S.C.co x' j 0 ^ l ^ (2 * f) - S.C.co x' j 0‖ ≤ ρ := ((P.cs ⟨_, hk j 0⟩).2.2.2.2.1 hc1).2.2
  have hd := isApproxFrobeniusPower_sub hl hq (isApproxFrobeniusPower_pow (m := 2 * f) hρ0 hO.1) (isApproxFrobeniusPower_pow (m := 2 * f) hρ0 hc1)
  have h1 : ‖(x₀ - S.C.co x' j 0) ^ l ^ (2 * f)‖ = 1 := by rw [norm_pow, hO.2 j hj, one_pow]
  have h2 : ‖x₀ ^ l ^ (2 * f) - S.C.co x' j 0 ^ l ^ (2 * f)‖ = 1 := norm_eq_one_of_norm_sub_lt_one₄ h1 (lt_of_le_of_lt hd.2.2 hρ1)
  refine norm_eq_one_of_norm_sub_lt_one₄ h2 ?_
  rw [show x₀ ^ l ^ (2 * f) - S.C.co x' j 0 - (x₀ ^ l ^ (2 * f) - S.C.co x' j 0 ^ l ^ (2 * f)) =
    S.C.co x' j 0 ^ l ^ (2 * f) - S.C.co x' j 0 by ring]
  exact lt_of_le_of_lt hcq hρ1
end U

end PadicSections.G.LocalCurveModels
