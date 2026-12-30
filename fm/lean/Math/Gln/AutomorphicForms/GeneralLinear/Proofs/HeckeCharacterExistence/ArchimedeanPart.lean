import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.HeckeCharacterConstruction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleClassCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.Hk

variable {k : Type} [Field k] [NumberField k]

def arr (z : (k →+* ℂ) → (Ad k)ˣ → ℂ) (m : (k →+* ℂ) → ℤ) (t : (k →+* ℂ) → ℝ) (x : (Ad k)ˣ) : ℂ :=
  ∏ ι : k →+* ℂ, (z ι x / conj (z ι x)) ^ m ι * Complex.exp ((t ι * Real.log ‖z ι x‖ : ℝ) * I)

section
variable {z : (k →+* ℂ) → (Ad k)ˣ → ℂ} {m : (k →+* ℂ) → ℤ} {t : (k →+* ℂ) → ℝ}

theorem archimedeanPart_mul (hzm : ∀ ι x y, z ι (x * y) = z ι x * z ι y) (hz0 : ∀ ι x, z ι x ≠ 0) (x y : (Ad k)ˣ) :
    arr z m t (x * y) = arr z m t x * arr z m t y := by
  unfold arr
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ι _
  have e1 : z ι (x * y) / conj (z ι (x * y)) = (z ι x / conj (z ι x)) * (z ι y / conj (z ι y)) := by
    rw [hzm, map_mul, mul_div_mul_comm]
  have e2 : Complex.exp ((t ι * Real.log ‖z ι (x * y)‖ : ℝ) * I) =
      Complex.exp ((t ι * Real.log ‖z ι x‖ : ℝ) * I) * Complex.exp ((t ι * Real.log ‖z ι y‖ : ℝ) * I) := by
    rw [← Complex.exp_add, hzm, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 (hz0 ι x)) (norm_ne_zero_iff.2 (hz0 ι y))]
    congr 1
    push_cast
    ring
  rw [e1, e2, mul_zpow]
  ring

theorem norm_arr_eq_one (hz0 : ∀ ι x, z ι x ≠ 0) (x : (Ad k)ˣ) : ‖arr z m t x‖ = 1 := by
  unfold arr
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro ι _
  rw [norm_mul, norm_zpow, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hz0 ι x)), one_zpow,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_arr (hzc : ∀ ι, Continuous (z ι)) (hz0 : ∀ ι x, z ι x ≠ 0) : Continuous (arr z m t) := by
  unfold arr
  apply continuous_finsetProd
  intro ι _
  have hc : Continuous fun x => conj (z ι x) := Complex.continuous_conj.comp (hzc ι)
  have hd : Continuous fun x => z ι x / conj (z ι x) :=
    (hzc ι).div hc (fun x => by simpa using hz0 ι x)
  have hp : Continuous fun x => (z ι x / conj (z ι x)) ^ m ι :=
    hd.zpow₀ (m ι) (fun x => Or.inl (div_ne_zero (hz0 ι x) (by simpa using hz0 ι x)))
  have hl : Continuous fun x => Real.log ‖z ι x‖ :=
    (continuous_norm.comp (hzc ι)).log (fun x => norm_ne_zero_iff.2 (hz0 ι x))
  have he : Continuous fun x => Complex.exp ((t ι * Real.log ‖z ι x‖ : ℝ) * I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul hl)).mul continuous_const)
  exact hp.mul he

theorem arr_eq_ac_of_eq_embedding (γ : k) (x : (Ad k)ˣ) (hz : ∀ ι, z ι x = ι γ) : arr z m t x = ac m t γ := by
  unfold arr ac
  simp only [hz]

theorem archimedeanPart_eq_one (x : (Ad k)ˣ) (hz : ∀ ι, z ι x = 1) : arr z m t x = 1 := by
  unfold arr
  simp [hz]

end

end GeneralLinearForms.Proofs₂.IdeleClassCharacterExistence
