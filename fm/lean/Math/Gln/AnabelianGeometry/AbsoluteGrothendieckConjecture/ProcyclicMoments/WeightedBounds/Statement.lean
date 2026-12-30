import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def P (r : ℝ) : ℝ := (p : ℝ) ^ (-r)

def rho (e : ℕ) : ℝ := 1 / ((p ^ e).totient : ℝ)

def IsWeightedBounded (ρ c : ℝ) (g : ℂ_[p][X]) : Prop := ∀ k : ℕ, ‖g.coeff k‖ * P p (k * ρ) ≤ c

def WeightedBoundMulXSubC : Prop :=
  ∀ (ρ c : ℝ) (r : ℂ_[p]) (g : ℂ_[p][X]), ‖r‖ ≤ P p ρ → IsWeightedBounded p ρ c g →
    IsWeightedBounded p ρ (c * P p ρ) ((X - C r) * g)

def WeightedBoundProd : Prop :=
  ∀ (ρ : ℝ) (n : ℕ) (r : Fin n → ℂ_[p]), (∀ i, ‖r i‖ ≤ P p ρ) →
    IsWeightedBounded p ρ (P p (n * ρ)) (∏ i, (X - C (r i)))

def WeightedBoundDivByMonic : Prop :=
  ∀ (ρ : ℝ) (om : ℂ_[p][X]), om.Monic → IsWeightedBounded p ρ (P p (om.natDegree * ρ)) om →
    ∀ k : ℕ, IsWeightedBounded p ρ (P p (k * ρ)) (X ^ k %ₘ om)

def UnitriangularInverseBound : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ_[p]) (al : Fin n → ℝ),
    A.BlockTriangular id → (∀ i, A i i = 1) → (∀ i, 0 ≤ al i) →
    (∀ i j, ‖A i j‖ * al i ≤ al j) → ∀ i j, ‖A⁻¹ i j‖ * al i ≤ al j

def ap (e : ℕ) (x : ℤ_[p]) : ℕ := (PadicInt.toZModPow e x).val

def del (e b : ℕ) (x : ℤ_[p]) : ℂ_[p] := if ap p e x = b then 1 else 0

def levelBinomialFunction (e k : ℕ) (x : ℤ_[p]) : ℂ_[p] := ((ap p e x).choose k : ℂ_[p])

def LevelBasesIntegralChange : Prop :=
  (∀ e k x, levelBinomialFunction p e k x = ∑ b ∈ Finset.range (p ^ e), ((b.choose k : ℕ) : ℂ_[p]) * del p e b x) ∧
  ∀ e b x, del p e b x =
    ∑ k ∈ Finset.range (p ^ e), (((-1 : ℤ) ^ (k - b) * (k.choose b : ℤ) : ℤ) : ℂ_[p]) * levelBinomialFunction p e k x

def tens {ι : Type} [Fintype ι] (u : ℕ → ℤ_[p] → ℂ_[p]) (K : ι → ℕ) (x : Lat p ι) : ℂ_[p] :=
  ∏ l, u (K l) (x l)

def TensorWeightedMassBound {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (u : ℕ → ℤ_[p] → ℂ_[p]) (al : ℕ → ℝ)
    (q : ℕ) (c : ℝ) : Prop :=
  ∀ K : ι → ℕ, (∀ l, K l < q) → ∀ f : LocallyConstant (Lat p ι) ℂ_[p],
    (∀ x, f x = tens p u K x) → ‖μ f‖ * ∏ l, al (K l) ≤ c

def TensorStep : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (u v : ℕ → ℤ_[p] → ℂ_[p]) (A : ℕ → ℕ → ℂ_[p])
    (al be : ℕ → ℝ) (q q' : ℕ) (c : ℝ),
    (∀ i < q, ∀ x, u i x = ∑ j ∈ Finset.range q', A i j * v j x) →
    (∀ i < q, ∀ j < q', ‖A i j‖ * al i ≤ be j) → (∀ j, 0 ≤ be j) →
    (∀ K : ι → ℕ, (∀ l, K l < q') → ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p v K x) →
    (∀ i, 0 ≤ al i) → 0 ≤ c → TensorWeightedMassBound p μ v be q' c → TensorWeightedMassBound p μ u al q c

def BB {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (e : ℕ) (ρ c : ℝ) : Prop :=
  TensorWeightedMassBound p μ (levelBinomialFunction p e) (fun k => P p (k * ρ)) (p ^ e) c

def CyclotomicNewtonPolynomial (ζ : ℂ_[p]) (j : ℕ) : ℂ_[p][X] := ∏ a ∈ Finset.range j, (X - C (ζ ^ a - 1))

def nm (ζ : ℂ_[p]) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ_[p] := fun k j => (CyclotomicNewtonPolynomial p ζ j).coeff k

def gam (e : ℕ) (ζ : ℂ_[p]) (j : ℕ) (x : ℤ_[p]) : ℂ_[p] :=
  if h : j < p ^ e then ∑ k : Fin (p ^ e), (nm p ζ (p ^ e))⁻¹ ⟨j, h⟩ k * levelBinomialFunction p e k x else 0

def WeightedMassBoundLevelMono : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (e e' : ℕ) (ρ c : ℝ), 1 ≤ e → e ≤ e' →
    0 ≤ ρ → ρ ≤ rho p e → BB p μ e' ρ c → BB p μ e ρ c

def BinomialDualWeightedBoundIff : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (e : ℕ) (ζ : ℂ_[p]) (ρ c : ℝ), 1 ≤ e →
    IsPrimitiveRoot ζ (p ^ e) → 0 ≤ ρ → ρ ≤ rho p e →
    (BB p μ e ρ c ↔ TensorWeightedMassBound p μ (gam p e ζ) (fun j => P p (j * ρ)) (p ^ e) c)

def GridValueNormBound : Prop :=
  ∀ (e : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ e) → ∀ j u : ℕ, j ≤ u → u < p ^ e →
    ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ u - 1)‖ ≤ ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖

def chr (e : ℕ) (ζ : ℂ_[p]) (u : ℕ) (x : ℤ_[p]) : ℂ_[p] := ζ ^ (u * ap p e x)

def Wd_Cut : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (e : ℕ) (ζ : ℂ_[p]), 2 ≤ e →
    IsPrimitiveRoot ζ (p ^ e) → FT p μ 1 →
    TensorWeightedMassBound p μ (gam p e ζ) (fun j => P p (j * rho p e + ((e : ℝ) - 1) * j / (p : ℝ) ^ e)) (p ^ e) 1

def BinomialBoundDescent : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (e : ℕ) (t : ℝ), FT p μ 1 → 2 ≤ e → 0 ≤ t →
    BB p μ (e + 1) (rho p (e + 1)) ((p : ℝ) ^ t) →
    BB p μ e (rho p e) ((p : ℝ) ^ (t * ((e : ℝ) - 1) / e))

def BinomialBoundInitial : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (m : ℕ) (x : ℝ), 0 ≤ x →
    (∀ a f, IsInd p f (cell p m a) → ‖μ f‖ ≤ (p : ℝ) ^ x) → BB p μ m 0 ((p : ℝ) ^ x)

def BinomialBoundLevelOne : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (ρ y : ℝ), 0 ≤ ρ → BB p μ 1 ρ ((p : ℝ) ^ y) →
    ∀ a f, IsInd p f (cell p 1 a) →
      ‖μ f‖ ≤ (p : ℝ) ^ (y + Fintype.card ι * ((p : ℝ) - 1) * ρ)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
