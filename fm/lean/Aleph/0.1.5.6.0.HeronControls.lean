import Aleph.«0.1.5.4.0.GaussianLocalization»

/-!
# Concrete non-contraction controls for Heron iteration

The exact fractions and their one-step differences live in the constructed Gaussian
localization. The listed frontier questions retain their open status.
-/

namespace Aleph.Arithmetic.HeronControls

/-- Helper embedding `Int → _root_.Aleph.Arithmetic.GaussianFractions.SnGaussRat` via `_root_.Aleph.Arithmetic.Balance.intToBalInt`. -/
def intRat (k : Int) : _root_.Aleph.Arithmetic.GaussianFractions.SnGaussRat :=
  _root_.Aleph.Arithmetic.GaussianFractions.embedGauss (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt k))

theorem intRat_ne_zero {k : Int} (hk : k ≠ 0) :
    _root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt k) ≠ _root_.Aleph.Arithmetic.Gaussian.gZero := by
  intro h
  have h1 := congrArg (fun z => _root_.Aleph.Arithmetic.Balance.balIntToInt z.re) h
  change _root_.Aleph.Arithmetic.Balance.balIntToInt (_root_.Aleph.Arithmetic.Balance.intToBalInt k) =
      _root_.Aleph.Arithmetic.Balance.balIntToInt _root_.Aleph.Arithmetic.Balance.bZero at h1
  rw [_root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt] at h1
  exact hk h1

/-- Exact rational non-contraction witness for `heronStep` at `x = 1/2` in `SnGaussRat`:
`|x² - 2| = 7/4 = 28/16`, whereas `|heronStep(1/2)² - 2| = |(9/4)² - 2| = 49/16 > 28/16`. -/
theorem heron_non_contraction_half :
    let x := _root_.Aleph.Arithmetic.GaussianFractions.qHalf
    let fx := _root_.Aleph.Arithmetic.GaussianFractions.heronStep x
    let r7_4 := _root_.Aleph.Arithmetic.GaussianFractions.qMk
      (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 7))
      (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 4))
      (intRat_ne_zero (by omega))
    let r49_16 := _root_.Aleph.Arithmetic.GaussianFractions.qMk
      (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 49))
      (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 16))
      (intRat_ne_zero (by omega))
    x ≠ _root_.Aleph.Arithmetic.GaussianFractions.qZero ∧
    _root_.Aleph.Arithmetic.GaussianFractions.qSub (_root_.Aleph.Arithmetic.GaussianFractions.qMul x x) _root_.Aleph.Arithmetic.GaussianFractions.qTwo = _root_.Aleph.Arithmetic.GaussianFractions.qNeg r7_4 ∧
    _root_.Aleph.Arithmetic.GaussianFractions.qSub (_root_.Aleph.Arithmetic.GaussianFractions.qMul fx fx) _root_.Aleph.Arithmetic.GaussianFractions.qTwo = r49_16 ∧
    (7 * 16 < 49 * 4) := by
  have hxNe : _root_.Aleph.Arithmetic.GaussianFractions.qHalf ≠ _root_.Aleph.Arithmetic.GaussianFractions.qZero := by
    intro h
    have hmul := congrArg (fun u => _root_.Aleph.Arithmetic.GaussianFractions.qMul _root_.Aleph.Arithmetic.GaussianFractions.qTwo u) h
    rw [_root_.Aleph.Arithmetic.GaussianFractions.snGaussRat_resolves_half, _root_.Aleph.Arithmetic.GaussianFractions.qMul_zero_right] at hmul
    exact _root_.Aleph.Arithmetic.GaussianFractions.gOne_ne_gZero (by
      have h' : _root_.Aleph.Arithmetic.GaussianFractions.embedGauss _root_.Aleph.Arithmetic.Gaussian.gOne =
          _root_.Aleph.Arithmetic.GaussianFractions.embedGauss _root_.Aleph.Arithmetic.Gaussian.gZero := hmul
      exact _root_.Aleph.Arithmetic.GaussianFractions.embedGauss_inj h')
  have hInvHalf : _root_.Aleph.Arithmetic.GaussianFractions.qInv _root_.Aleph.Arithmetic.GaussianFractions.qHalf = _root_.Aleph.Arithmetic.GaussianFractions.qTwo := by
    have h1 : _root_.Aleph.Arithmetic.GaussianFractions.qInv _root_.Aleph.Arithmetic.GaussianFractions.qHalf =
        _root_.Aleph.Arithmetic.GaussianFractions.qMul (_root_.Aleph.Arithmetic.GaussianFractions.qInv _root_.Aleph.Arithmetic.GaussianFractions.qHalf) _root_.Aleph.Arithmetic.GaussianFractions.qOne :=
      (_root_.Aleph.Arithmetic.GaussianFractions.qMul_one_right _).symm
    rw [h1, ← _root_.Aleph.Arithmetic.GaussianFractions.snGaussRat_resolves_half, ← _root_.Aleph.Arithmetic.GaussianFractions.qMul_assoc,
        _root_.Aleph.Arithmetic.GaussianFractions.qMul_comm (_root_.Aleph.Arithmetic.GaussianFractions.qInv _root_.Aleph.Arithmetic.GaussianFractions.qHalf) _root_.Aleph.Arithmetic.GaussianFractions.qTwo,
        _root_.Aleph.Arithmetic.GaussianFractions.qMul_assoc, _root_.Aleph.Arithmetic.GaussianFractions.qMul_inv_left _ hxNe,
        _root_.Aleph.Arithmetic.GaussianFractions.qMul_one_right]
  have hQuad : _root_.Aleph.Arithmetic.GaussianFractions.qSub (_root_.Aleph.Arithmetic.GaussianFractions.qMul _root_.Aleph.Arithmetic.GaussianFractions.qHalf _root_.Aleph.Arithmetic.GaussianFractions.qHalf)
      _root_.Aleph.Arithmetic.GaussianFractions.qTwo =
      _root_.Aleph.Arithmetic.GaussianFractions.qNeg (_root_.Aleph.Arithmetic.GaussianFractions.qMk (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 7))
        (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 4)) (intRat_ne_zero (by omega))) := by
    dsimp only [_root_.Aleph.Arithmetic.GaussianFractions.qHalf, _root_.Aleph.Arithmetic.GaussianFractions.qTwo, _root_.Aleph.Arithmetic.GaussianFractions.qNeg, _root_.Aleph.Arithmetic.GaussianFractions.qSub]
    apply _root_.Aleph.Arithmetic.GaussianFractions.qMk_sound
    apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext
    · apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective
      simp [_root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.gAdd, _root_.Aleph.Arithmetic.Gaussian.gNeg, _root_.Aleph.Arithmetic.Gaussian.bSub,
        _root_.Aleph.Arithmetic.Gaussian.embedInt, _root_.Aleph.Arithmetic.Balance.bTwo,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg, _root_.Aleph.Arithmetic.Balance.balIntToInt_mul,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]
      rfl
    · apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective
      simp [_root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.gAdd, _root_.Aleph.Arithmetic.Gaussian.gNeg, _root_.Aleph.Arithmetic.Gaussian.bSub,
        _root_.Aleph.Arithmetic.Gaussian.embedInt, _root_.Aleph.Arithmetic.Balance.bTwo,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg, _root_.Aleph.Arithmetic.Balance.balIntToInt_mul,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]
      rfl
  have hFxEq : _root_.Aleph.Arithmetic.GaussianFractions.heronStep _root_.Aleph.Arithmetic.GaussianFractions.qHalf =
      _root_.Aleph.Arithmetic.GaussianFractions.qMk (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 9))
        (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 4)) (intRat_ne_zero (by omega)) := by
    dsimp only [_root_.Aleph.Arithmetic.GaussianFractions.heronStep, _root_.Aleph.Arithmetic.GaussianFractions.qDiv]
    rw [hInvHalf]
    dsimp only [_root_.Aleph.Arithmetic.GaussianFractions.qHalf, _root_.Aleph.Arithmetic.GaussianFractions.qTwo]
    apply _root_.Aleph.Arithmetic.GaussianFractions.qMk_sound
    apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext
    · apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective
      simp [_root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.gAdd, _root_.Aleph.Arithmetic.Gaussian.bSub, _root_.Aleph.Arithmetic.Gaussian.embedInt,
        _root_.Aleph.Arithmetic.Balance.bTwo, _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_mul, _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]
      rfl
    · apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective
      simp [_root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.gAdd, _root_.Aleph.Arithmetic.Gaussian.bSub, _root_.Aleph.Arithmetic.Gaussian.embedInt,
        _root_.Aleph.Arithmetic.Balance.bTwo, _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_mul, _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]
      rfl
  have hHeronQuad : _root_.Aleph.Arithmetic.GaussianFractions.qSub
      (_root_.Aleph.Arithmetic.GaussianFractions.qMul (_root_.Aleph.Arithmetic.GaussianFractions.heronStep _root_.Aleph.Arithmetic.GaussianFractions.qHalf)
        (_root_.Aleph.Arithmetic.GaussianFractions.heronStep _root_.Aleph.Arithmetic.GaussianFractions.qHalf))
      _root_.Aleph.Arithmetic.GaussianFractions.qTwo =
      _root_.Aleph.Arithmetic.GaussianFractions.qMk (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 49))
        (_root_.Aleph.Arithmetic.Gaussian.embedInt (_root_.Aleph.Arithmetic.Balance.intToBalInt 16)) (intRat_ne_zero (by omega)) := by
    rw [hFxEq]
    dsimp only [_root_.Aleph.Arithmetic.GaussianFractions.qSub, _root_.Aleph.Arithmetic.GaussianFractions.qTwo, _root_.Aleph.Arithmetic.GaussianFractions.qNeg]
    apply _root_.Aleph.Arithmetic.GaussianFractions.qMk_sound
    apply _root_.Aleph.Arithmetic.Gaussian.snGauss_ext
    · apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective
      simp [_root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.gAdd, _root_.Aleph.Arithmetic.Gaussian.gNeg, _root_.Aleph.Arithmetic.Gaussian.bSub,
        _root_.Aleph.Arithmetic.Gaussian.embedInt, _root_.Aleph.Arithmetic.Balance.bTwo,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg, _root_.Aleph.Arithmetic.Balance.balIntToInt_mul,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]
      rfl
    · apply _root_.Aleph.Arithmetic.Balance.balIntToInt_injective
      simp [_root_.Aleph.Arithmetic.Gaussian.gMul, _root_.Aleph.Arithmetic.Gaussian.gAdd, _root_.Aleph.Arithmetic.Gaussian.gNeg, _root_.Aleph.Arithmetic.Gaussian.bSub,
        _root_.Aleph.Arithmetic.Gaussian.embedInt, _root_.Aleph.Arithmetic.Balance.bTwo,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_add, _root_.Aleph.Arithmetic.Balance.balIntToInt_neg, _root_.Aleph.Arithmetic.Balance.balIntToInt_mul,
        _root_.Aleph.Arithmetic.Balance.balIntToInt_intToBalInt]
      rfl
  refine ⟨hxNe, hQuad, hHeronQuad, by decide⟩

/-- Exact integer residual check for `x = 1/10`: `|x² - 2| = 199/100 < 39601/400 = |heronStep(1/10)² - 2|`. -/
theorem heron_non_contraction_one_tenth_nat :
    let xNum := 1
    let xDen := 10
    let hxNum := xNum * xNum + 2 * xDen * xDen
    let hxDen := 2 * xNum * xDen
    (hxNum = 201 ∧ hxDen = 20) ∧
    (2 * xDen * xDen - xNum * xNum = 199) ∧
    (hxNum * hxNum - 2 * hxDen * hxDen = 39601) ∧
    (199 * 4 < 39601) := by
  decide

/-- Typed open-frontier ledger for `ANA-001-SN` (`Q-01`..`Q-07`), explicitly marked open. -/
inductive OpenFrontierId where
  | q01_initialTransition
  | q02_repairTransport
  | q03_evolvingTower
  | q04_rivalLowerBounds
  | q05_constructiveInverse
  | q06_realizedQuotient
  | q07_analyticCompletion
  deriving DecidableEq, Repr

structure OpenFrontierEntry where
  id : OpenFrontierId
  settledInCore : Bool
  deriving DecidableEq, Repr

def ana001OpenFrontier : List OpenFrontierEntry :=
  [ ⟨.q01_initialTransition, false⟩
  , ⟨.q02_repairTransport, false⟩
  , ⟨.q03_evolvingTower, false⟩
  , ⟨.q04_rivalLowerBounds, false⟩
  , ⟨.q05_constructiveInverse, false⟩
  , ⟨.q06_realizedQuotient, false⟩
  , ⟨.q07_analyticCompletion, false⟩ ]

theorem ana001_open_frontier_none_claimed_settled :
    ana001OpenFrontier.all (fun e => !e.settledInCore) = true := by
  decide

#print axioms heron_non_contraction_half
#print axioms heron_non_contraction_one_tenth_nat

end Aleph.Arithmetic.HeronControls
