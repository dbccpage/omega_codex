import Aleph.«0.7.2.0.0.FiniteArithmeticReadouts»
import Aleph.«0.1.5.3.0.GaussianIntegers»

/-!
# Transport between finite Gaussian readouts and the constructed Gaussian ring

The two conversions are inverse on all inputs and preserve zero, one, addition,
multiplication and conjugation. The finite overlap and cancellation laws are transported
through this interpretation.
-/

namespace Aleph.GaussianReadouts

/-- Canonical ring map from `_root_.Aleph.FiniteArithmeticReadouts.GI` (`Z[i]`) to `_root_.Aleph.Arithmetic.Gaussian.SnGauss`. -/
def giToSnGauss (z : _root_.Aleph.FiniteArithmeticReadouts.GI) : _root_.Aleph.Arithmetic.Gaussian.SnGauss :=
  ⟨_root_.Aleph.Arithmetic.Balance.intToBalInt z.re, _root_.Aleph.Arithmetic.Balance.intToBalInt z.im⟩

/-- Canonical inverse map from `_root_.Aleph.Arithmetic.Gaussian.SnGauss` back to `_root_.Aleph.FiniteArithmeticReadouts.GI`. -/
def snGaussToGI (z : _root_.Aleph.Arithmetic.Gaussian.SnGauss) : _root_.Aleph.FiniteArithmeticReadouts.GI :=
  ⟨_root_.Aleph.Arithmetic.Balance.balIntToInt z.re, _root_.Aleph.Arithmetic.Balance.balIntToInt z.im⟩

theorem snGaussToGI_giToSnGauss (z : _root_.Aleph.FiniteArithmeticReadouts.GI) :
    snGaussToGI (giToSnGauss z) = z := by
  cases z
  simp [snGaussToGI, giToSnGauss, _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]

theorem giToSnGauss_snGaussToGI (z : _root_.Aleph.Arithmetic.Gaussian.SnGauss) :
    giToSnGauss (snGaussToGI z) = z := by
  cases z
  simp [giToSnGauss, snGaussToGI, _root_.Aleph.Arithmetic.Balance.intToBalInt_balIntToInt]

theorem giToSnGauss_zero : giToSnGauss _root_.Aleph.FiniteArithmeticReadouts.GI.zero = _root_.Aleph.Arithmetic.Gaussian.gZero := by
  apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext <;> apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective <;> rfl

theorem giToSnGauss_one : giToSnGauss _root_.Aleph.FiniteArithmeticReadouts.GI.one = _root_.Aleph.Arithmetic.Gaussian.gOne := by
  apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext <;> apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective <;> rfl

theorem giToSnGauss_add (a b : _root_.Aleph.FiniteArithmeticReadouts.GI) :
    giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.GI.add a b) =
      _root_.Aleph.Arithmetic.Gaussian.gAdd (giToSnGauss a) (giToSnGauss b) := by
  apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext <;> apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective <;>
    simp [giToSnGauss, _root_.Aleph.FiniteArithmeticReadouts.GI.add, _root_.Aleph.Arithmetic.Gaussian.gAdd,
      _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]

theorem giToSnGauss_mul (a b : _root_.Aleph.FiniteArithmeticReadouts.GI) :
    giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.GI.mul a b) =
      _root_.Aleph.Arithmetic.Gaussian.gMul (giToSnGauss a) (giToSnGauss b) := by
  apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext <;> apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective <;>
    simp [giToSnGauss, _root_.Aleph.FiniteArithmeticReadouts.GI.mul, _root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.bSub,
      _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg,
      _root_.Aleph.Arithmetic.Balance.balIntToInt_mul, _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt, Int.sub_eq_add_neg]

theorem giToSnGauss_conj (a : _root_.Aleph.FiniteArithmeticReadouts.GI) :
    giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.GI.conj a) = _root_.Aleph.Arithmetic.Gaussian.gConj (giToSnGauss a) := by
  apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext <;> apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective <;>
    simp [giToSnGauss, _root_.Aleph.FiniteArithmeticReadouts.GI.conj, _root_.Aleph.Arithmetic.Gaussian.gConj,
      _root_.Aleph.Arithmetic.Balance.balIntToInt_neg, _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]

/-- OpenAI `279-01` Lemma 3.2 exact overlap transported into `_root_.Aleph.Arithmetic.Gaussian.SnGauss`. -/
theorem openai_279_lemma32_in_snGauss (M q r : Nat) (hM : 0 < M) (hr : r < M) :
    giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.chiOverlapNum M (q * M + r)) =
      giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.gNum M q r) :=
  congrArg giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.openai_279_lemma32_exact M q r hM hr)

/-- Contrasts positive `ZeroSumFree` arithmetic (`Nat` cannot cancel nonzero summands)
against signed cancellation inside `_root_.Aleph.Arithmetic.Gaussian.SnGauss`. -/
theorem rsb_zero_sum_free_vs_snGauss_cancel :
    (∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0) ∧
      _root_.Aleph.Arithmetic.Gaussian.gAdd _root_.Aleph.Arithmetic.Gaussian.gOne (_root_.Aleph.Arithmetic.Gaussian.gNeg _root_.Aleph.Arithmetic.Gaussian.gOne) =
        _root_.Aleph.Arithmetic.Gaussian.gZero :=
  ⟨_root_.Aleph.FiniteArithmeticReadouts.nat_zero_sum_free_no_cancel, _root_.Aleph.Arithmetic.Gaussian.gAdd_neg_right _root_.Aleph.Arithmetic.Gaussian.gOne⟩

#print axioms snGaussToGI_giToSnGauss
#print axioms giToSnGauss_snGaussToGI
#print axioms giToSnGauss_mul
#print axioms rsb_zero_sum_free_vs_snGauss_cancel

end Aleph.GaussianReadouts
