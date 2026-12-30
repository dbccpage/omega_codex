import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.FunctionalEquation.RankinSelbergIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.Translation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Modulus.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity

open NumberField IsDedekindDomain RamanujanSelberg Complex MeasureTheory Matrix Filter
open scoped Classical ENNReal Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.Proofs₂.GammaGlobalFunctionalEquation

namespace GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem fourierCoeff_central_mul {n : ℕ} (c : k) (φ : G k n → ℂ) (z : G k n) (hz : ∀ g, z * g = g * z) (hφ : ∀ g, φ (z * g) = φ g) :
    ∀ j g, coF c φ j (z * g) = coF c φ j g
  | 0, g => hφ g
  | j + 1, g => by
    show step c _ (coF c φ j) (z * g) = step c _ (coF c φ j) g
    unfold step
    congr 1; funext x
    rw [← mul_assoc, ← hz, mul_assoc, fourierCoeff_central_mul c φ z hz hφ j]

theorem um (j : ℕ) : Units.map (algebraMap k (Ad k)).toMonoidHom ((-1) ^ j) = (-1) ^ j := by
  rw [map_pow]; congr 1; ext; simp

theorem diagonal_signs_eq_rat (hmat : ReductionTheory.St_mat) {n : ℕ} (f : Fin n → ℕ) : (dg (fun i => (-1) ^ f i) : G k n) = rat (dg fun i => (-1) ^ f i) := by
  show _ = GeneralLinearGroup.map (algebraMap k (Ad k)) _
  rw [((hmat k n).map (Ad k) (algebraMap k (Ad k))).2.2.1]
  congr 1; funext i; rw [um]

theorem cen {R : Type} [CommRing R] {n : ℕ} (a : Rˣ) (g : GL (Fin n) R) : dg (fun _ => a) * g = g * dg (fun _ => a) := by
  apply Units.ext
  ext i j
  simp [dg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem co_cen (hmat : ReductionTheory.St_mat) {n : ℕ} (c : k) (p j : ℕ) (φ : G k n → ℂ) (hφ : IsInvariantRationalUnipotentFromRow n φ) (g : G k n) :
    co c p φ (dg (fun _ => (-1) ^ j) * g) = co c p φ g :=
  fourierCoeff_central_mul c φ _ (cen _) (fun g => by rw [diagonal_signs_eq_rat hmat]; exact hφ _ _ (((hmat k n).z0 _).2.2.2.2.1)) _ g

theorem id1 (hmat : ReductionTheory.St_mat) {R : Type} [CommRing R] (m : ℕ) :
    (dg (fun i => (-1) ^ i.val) : GL (Fin (m + 1)) R) = dg (fun _ => (-1) ^ m) * up m.le_succ (dg fun i : Fin m => (-1) ^ (m + i.val)) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul]
  show (diagonal fun i : Fin (m + 1) => (((-1) ^ i.val : Rˣ) : R)) i j = ((diagonal fun _ : Fin (m + 1) => (((-1) ^ m : Rˣ) : R)) * (up m.le_succ (dg fun i : Fin m => (-1) ^ (m + i.val)) : GL (Fin (m + 1)) R).val) i j
  rw [Matrix.diagonal_mul, ((hmat R (m + 1)).up m m.le_succ _).2.2.2.2]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq]
    by_cases e : i.val < m
    · rw [dif_pos ⟨e, e⟩]
      show _ = _ * (diagonal fun i : Fin m => (((-1) ^ (m + i.val) : Rˣ) : R)) _ _
      rw [diagonal_apply_eq, ← Units.val_mul, pow_add, ← mul_assoc, ← mul_pow]
      simp
    · rw [dif_neg (fun e' => e e'.1), if_pos rfl, mul_one]
      have : i.val = m := by omega
      rw [this]
  · rw [diagonal_apply_ne _ hij]
    by_cases e : i.val < m ∧ j.val < m
    · rw [dif_pos e]
      show _ = _ * (diagonal fun i : Fin m => (((-1) ^ (m + i.val) : Rˣ) : R)) _ _
      rw [diagonal_apply_ne _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))), mul_zero]
    · rw [dif_neg e, if_neg hij, mul_zero]

theorem id2 (hmat : ReductionTheory.St_mat) {R : Type} [CommRing R] (m : ℕ) :
    (dg (fun i => (-1) ^ i.val) : GL (Fin m) R) = dg (fun _ => (-1) ^ m) * dg fun i : Fin m => (-1) ^ (m + i.val) := by
  rw [← (hmat R m).dg.1]
  congr 1; funext i
  show _ = (-1 : Rˣ) ^ m * (-1) ^ (m + i.val)
  rw [pow_add, ← mul_assoc, ← mul_pow]; simp

end GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips
