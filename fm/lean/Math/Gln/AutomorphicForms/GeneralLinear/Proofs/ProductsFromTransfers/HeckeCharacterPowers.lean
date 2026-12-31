import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.UnramifiedHeckeCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterPowers₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ComplexPlaces GeneralLinearForms.ProductsFromTransfers

section
variable {k : Type} [Field k] [NumberField k]

theorem aW_pow_eq_aW_nat_mul (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (x : EE k) (j : ℕ) :
    archimedeanTypeCharacter n t x ^ j = archimedeanTypeCharacter (fun w => j * n w) (fun w => j * t w) x := by
  unfold archimedeanTypeCharacter
  rw [mul_pow, ← Finset.prod_pow, ← Complex.exp_nat_mul]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
  · congr 1
    have : (∑ w, (j : ℝ) * t w * w.mult * Real.log ‖cz w x‖ : ℝ) = j * ∑ w, t w * w.mult * Real.log ‖cz w x‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [this]; push_cast; ring

theorem char_pow {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (j : ℕ) : IsChar (χ ^ j) where
  cont := h.cont.pow j
  abs z := by simp [MonoidHom.pow_apply, h.abs]
  triv x := by rw [MonoidHom.pow_apply, h.triv, one_pow]

theorem infinityType_pow {n t} {χ : (Ad k)ˣ →* ℂ} (h : HasInfinityType₃ n t χ) (j : ℕ) : HasInfinityType₃ (fun w => j * n w) (fun w => j * t w) (χ ^ j) := by
  intro a ha
  rw [MonoidHom.pow_apply, h a ha, aW_pow_eq_aW_nat_mul]

theorem ChAt_pow_of_ChAt {χ : (Ad k)ˣ →* ℂ} {v : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ v e) (j : ℕ) : IsUnramifiedWithValueAt (χ ^ j) v (e ^ j) := by
  intro t i hi
  rw [MonoidHom.pow_apply, h t i hi, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]

end

end GeneralLinearForms.Proofs₂.HeckeCharacterPowers₂
