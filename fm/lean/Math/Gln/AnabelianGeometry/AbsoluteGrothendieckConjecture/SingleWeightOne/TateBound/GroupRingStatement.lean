import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev LatticeModPrimePow (h ν : ℕ) : Type := Fin h → ZMod (p ^ ν)

def basisElementSubOne {h : ℕ} (ν : ℕ) (i : Fin h) : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν) :=
  AddMonoidAlgebra.single (Pi.single i 1) 1 - 1

def augmentationMonomialCoeff {h : ℕ} (ν : ℕ) (L : Fin h →₀ ℕ) (b : LatticeModPrimePow p h ν) : ℤ_[p] :=
  (∏ i, basisElementSubOne p ν i ^ L i).coeff b

def matrixActZMod {h : ℕ} (ν : ℕ) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (b : LatticeModPrimePow p h ν) :
    LatticeModPrimePow p h ν :=
  fun j => ∑ k, b k * (PadicInt.toZModPow ν (A k j) : ZMod (p ^ ν))

def matrixBinomialSubst {h : ℕ} (A : Matrix (Fin h) (Fin h) ℤ_[p]) (k : Fin h) : padicIntMvPowerSeries p h :=
  (∏ j, onePlusXPadicPow p j (A k j)) - 1

def augmentationCoeffBound : Prop :=
  ∀ (h ν : ℕ) (L : Fin h →₀ ℕ) (b : LatticeModPrimePow p h ν),
    ‖augmentationMonomialCoeff p ν L b‖ ≤ (p : ℝ) ^ h * ((p : ℝ) ^ (-(1 / (p : ℝ) ^ ν))) ^ L.degree

def augmentationCoeffEquivariance : Prop :=
  ∀ (h ν : ℕ) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (M : Fin h →₀ ℕ) (b : LatticeModPrimePow p h ν),
    HasSum (fun L : Fin h →₀ ℕ => coeff L (∏ k, matrixBinomialSubst p A k ^ M k) * augmentationMonomialCoeff p ν L b)
      (∑ b' : LatticeModPrimePow p h ν, if matrixActZMod p ν A b' = b then augmentationMonomialCoeff p ν M b' else 0)

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
