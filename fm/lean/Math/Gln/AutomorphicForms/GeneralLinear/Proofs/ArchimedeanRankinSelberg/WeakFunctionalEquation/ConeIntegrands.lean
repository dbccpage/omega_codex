import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.ConeIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakEquationCone
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem hE (n : ℕ) : -((n : ℝ) - 1) / 2 - 1 ≠ 0 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro h; linarith

theorem m0 (n : ℕ) (b : Tri r → 𝕜) (a : Fin r) (h : b (dgT a) = 0) : ((md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ) = 0 := by
  rw [h, modulus_zero_eq, Real.zero_rpow (hE n)]; simp

theorem left_cone_integrand_eq_zero_of_diag_eq_zero (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin r) 𝕜 × (Tri r → 𝕜)) (a : Fin r) (h : p.2 (dgT a) = 0) :
    UnfoldedZetaIntegrand hr W X f p = 0 := by
  unfold UnfoldedZetaIntegrand
  rw [prod_eq_zero (mem_univ a) (by rw [m0 n _ a h, mul_zero]), mul_zero]

theorem right_cone_integrand_eq_zero_of_diag_eq_zero (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (p : (GL (Fin r) 𝕜 × (Tri r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜)) (a : Fin r)
    (h : p.1.2 (dgT a) = 0) : UnfoldedIntegrandRight hr W X f p = 0 := by
  unfold UnfoldedIntegrandRight
  rw [prod_eq_zero (mem_univ a) (by rw [m0 n _ a h, mul_zero]), mul_zero]

variable (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules)
include hch

theorem quasicharacter_mul (x : CharacterEntry) (t u : 𝕜ˣ) : ch x (t * u) = ch x t * ch x u := (((hch 𝕜).2.2.2.1 x).2.2 t u).1
theorem cone_character_ne_zero (x : CharacterEntry) (t : 𝕜ˣ) : ch x t ≠ 0 := (((hch 𝕜).2.2.2.1 x).2.2 t 1).2.1

theorem term (x : CharacterEntry) (c : 𝕜ˣ) (K : 𝕜ˣ → ℂ) (b : Tri r → 𝕜) (a : Fin r) (n : ℕ) :
    ch x (du b a) * ((md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ) * (K (c * du b a) / ch x (c * du b a)) =
      (ch x c)⁻¹ * (uk (fun u => K (c * u)) (b (dgT a)) * ((md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) := by
  by_cases h : b (dgT a) = 0
  · rw [m0 n b a h]; simp
  · have e : du b a = Units.mk0 _ h := by simp [ArchimedeanRankinSelberg.du, h]
    have h1 := cone_character_ne_zero hch x c
    have h2 := cone_character_ne_zero hch x (Units.mk0 _ h)
    rw [e, uk, dif_neg h, quasicharacter_mul hch]
    field_simp

theorem ptL (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (kL : Fin r → 𝕜ˣ → ℂ) (a : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (b : Tri r → 𝕜) :
    UnfoldedZetaIntegrand hr W X f (o, b) * ∏ i, (kL i (a i * du b i) / ch (xr r X i) (a i * du b i)) =
      (∏ i, ch (xr r X i) (a i))⁻¹ * (f (wl r * o) * L4 hr W kL a (up hr o) b) := by
  unfold UnfoldedZetaIntegrand L4
  rw [mul_assoc, ← prod_mul_distrib, prod_congr rfl fun i _ => term hch (xr r X i) (a i) (kL i) b i n, prod_mul_distrib, prod_inv_distrib]
  ring

theorem ptR (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (kR : Fin r → 𝕜ˣ → ℂ) (a : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (b : Tri r → 𝕜)
    (Y : Fin r → Fin (n - r - 1) → 𝕜) :
    UnfoldedIntegrandRight hr W X f ((o, b), Y) * ∏ i, (kR i (a i * (eps 𝕜 n * du b i)) / ch (xr r X i) (a i * (eps 𝕜 n * du b i))) =
      (∏ i, ch (xr r X i) (eps 𝕜 n))⁻¹ * ((∏ i, ch (xr r X i) (a i))⁻¹ * (f (wl r * o) * R4 W kR a (up hr o) (b, Y))) := by
  unfold UnfoldedIntegrandRight R4
  simp only [← mul_assoc (a _) (eps 𝕜 n), mul_comm (a _) (eps 𝕜 n)]
  rw [mul_assoc, ← prod_mul_distrib, prod_congr rfl fun i _ => term hch (xr r X i) (eps 𝕜 n * a i) (kR i) b i n, prod_mul_distrib, prod_inv_distrib]
  simp only [quasicharacter_mul hch, prod_mul_distrib, _root_.mul_inv]
  ring

end GeneralLinearForms.Proofs₂.WeakEquationCone
