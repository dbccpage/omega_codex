import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.CutOff
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Lam (x : LocalCorrespondence.LF) (n : ℕ) (φ : GL (Fin n) x.K → ℝ≥0∞) : ℝ≥0∞ := ∑' a, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ *
  ∫⁻ k : IntegralGLSubgroup x.v (Fin n), ∫⁻ u : WhittakerFunctionals.UpperUnipotentGroup n x.v, φ (u.1 * tμ n x.v a * k.1) ∂nu x n ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ

def UnipotentQuotientIntegral₃ (x : LocalCorrespondence.LF) (n : ℕ) (H : GL (Fin n) x.K → ℝ≥0∞) : ℝ≥0∞ := ∑' a, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ *
  ∫⁻ k : IntegralGLSubgroup x.v (Fin n), H (tμ n x.v a * k.1) ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ

theorem lam_eq : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : GL (Fin n) x.K → ℝ≥0∞, Measurable φ →
    ∫⁻ g, φ g ∂haarAny (GL (Fin n) x.K) = c * Lam x n φ :=
  lintegral_iwasawa_decomposition x.v (nu x n)

theorem lam_right {φ : GL (Fin n) x.K → ℝ≥0∞} (hφ : Measurable φ) (h : GL (Fin n) x.K) :
    Lam x n (fun g => φ (g * h)) = Lam x n φ := by
  obtain ⟨c, c0, c1, hc⟩ := lam_eq (x := x) (n := n)
  have e : ∫⁻ g, φ (g * h) ∂haarAny (GL (Fin n) x.K) = c * Lam x n (fun g => φ (g * h)) :=
    hc (fun g => φ (g * h)) (hφ.comp (measurable_mul_const h))
  rw [lintegral_mul_right_eq_self φ h, hc _ hφ] at e
  exact ((ENNReal.mul_right_inj c0 c1).1 e).symm

theorem lam_left {φ : GL (Fin n) x.K → ℝ≥0∞} (hφ : Measurable φ) (h : GL (Fin n) x.K) :
    Lam x n (fun g => φ (h * g)) = Lam x n φ := by
  obtain ⟨c, c0, c1, hc⟩ := lam_eq (x := x) (n := n)
  have e : ∫⁻ g, φ (h * g) ∂haarAny (GL (Fin n) x.K) = c * Lam x n (fun g => φ (h * g)) :=
    hc (fun g => φ (h * g)) (hφ.comp (measurable_const_mul h))
  rw [lintegral_mul_left_eq_self φ h, hc _ hφ] at e
  exact ((ENNReal.mul_right_inj c0 c1).1 e).symm

theorem lam_chi (H : GL (Fin n) x.K → ℝ≥0∞) (hN : ∀ u : WhittakerFunctionals.UpperUnipotentGroup n x.v, ∀ g, H (u.1 * g) = H g)
    (h : GL (Fin n) x.K) : Lam x n (fun g => H g * chi x n (g * h)) = UnipotentQuotientIntegral₃ x n H := by
  unfold Lam UnipotentQuotientIntegral₃
  refine tsum_congr fun a => congrArg _ (lintegral_congr fun k => ?_)
  have e : ∀ u : WhittakerFunctionals.UpperUnipotentGroup n x.v, H (u.1 * tμ n x.v a * k.1) * chi x n (u.1 * tμ n x.v a * k.1 * h) =
      H (tμ n x.v a * k.1) * chi x n (u.1 * (tμ n x.v a * k.1 * h)) := fun u => by
    rw [mul_assoc u.1, hN]; simp only [mul_assoc]
  simp only [e]
  have hmc : Measurable fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => chi x n (u.1 * (tμ n x.v a * k.1 * h)) :=
    chi_meas.comp (measurable_subtype_coe.mul_const _)
  rw [lintegral_const_mul _ hmc, chi_int, mul_one]

theorem lq_right {H : GL (Fin n) x.K → ℝ≥0∞} (hm : Measurable H) (hN : ∀ u : WhittakerFunctionals.UpperUnipotentGroup n x.v, ∀ g, H (u.1 * g) = H g)
    (h : GL (Fin n) x.K) : UnipotentQuotientIntegral₃ x n (fun g => H (g * h)) = UnipotentQuotientIntegral₃ x n H := by
  rw [← lam_chi (fun g => H (g * h)) (fun u g => by rw [mul_assoc, hN]) 1, ← lam_chi H hN h⁻¹]
  have e := lam_right (φ := fun g => H g * chi x n (g * h⁻¹))
    (hm.mul (chi_meas.comp (measurable_mul_const _))) h
  simp only [mul_inv_cancel_right, mul_one] at e ⊢
  exact e

end ArtinGaloisProofs.z6swap
