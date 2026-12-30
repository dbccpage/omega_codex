import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

def rr {n : ℕ} [NeZero n] (V : Fin n → ℤ) (g : GL (Fin n) K) : ℂ_[p] := Vec.inc (ref (K := K) (Z2 p) V g)

theorem p_ne : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

def pc (n k : ℕ) : GL (Fin n) K := Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 ((p : K) ^ k) (pow_ne_zero _ p_ne))

def av {n : ℕ} (V : Fin n → ℤ) (j : Fin n) : ℤ := V j + j

def eP {n : ℕ} (V : Fin n → ℤ) (k : ℤ) (j : Fin n) : ℕ :=
  (if h : j.1 + 1 < n then av V j - av V ⟨_, h⟩ else k + av V j - n).toNat

def eR {n : ℕ} (V : Fin n → ℤ) (k : ℤ) (j : Fin n) : ℕ :=
  (if h : j.1 + 1 < n then av V (Fin.rev ⟨_, h⟩) - av V j.rev else -k - av V j.rev).toNat

def tl {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (X : Matrix (Fin n) (Fin n) R) : R :=
  (X.submatrix (Fin.castLE j.2) (Fin.castLE j.2)).det

def pP {n : ℕ} (V : Fin n → ℤ) (k : ℤ) : MvPolynomial (Fin n × Fin n) ℂ_[p] :=
  ∏ j, tl j (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ_[p]) ^ eP V k j

def pR {n : ℕ} (V : Fin n → ℤ) (k : ℤ) : MvPolynomial (Fin n × Fin n) ℂ_[p] :=
  ∏ j, tl j ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ_[p]).submatrix Fin.rev Fin.rev) ^ eR V k j

variable (F : Model 𝔈 K) (s : Bool)

def PP {n : ℕ} (V : Fin n → ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : MvPolynomial (F.Idx n) ℂ_[p] :=
  ∏ i : Fin F.a, MvPolynomial.rename (fun e : Fin n × Fin n => ((i, e) : F.Idx n)) (pP V (integerWeights χ (F.emb (s, i))))

def RR {n : ℕ} (V : Fin n → ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : MvPolynomial (F.Idx n) ℂ_[p] :=
  ∏ i : Fin F.a, MvPolynomial.rename (fun e : Fin n × Fin n => ((i, e) : F.Idx n)) (pR V (integerWeights χ (F.emb (!s, i))))

def WeightPowerConstant {n : ℕ} (V : Fin n → ℤ) (x : Vec.Pt K) : ℂ_[p] :=
  ((p : ℂ_[p]) ^ (((x.n / 2 : ℕ) : ℤ) * (n * ∑ σ, integerWeights x.χ σ + Fintype.card (Emb p K) * ∑ j, av V j)))⁻¹

def Psi {n : ℕ} (V : Fin n → ℤ) (x : Vec.Pt K) (g : GL (Fin n) K) : ℂ_[p] :=
  open Classical in if pc n (x.n / 2) * g ∈ iwahoriSubgroup₈ K n then WeightPowerConstant V x * ((sm x.χ (pc n (x.n / 2) * g).det : ℂ_[p]))⁻¹ else 0

def TT {n : ℕ} (V : Fin n → ℤ) (x : Vec.Pt K) : EF.Op.DominantFunction F n :=
  open Classical in if h : IsCc (Psi V x) then ⟨Psi V x, h, PP F s V x.χ, RR F s V x.χ⟩
  else ⟨fun _ => 0, ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩, PP F s V x.χ, RR F s V x.χ⟩

end ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
