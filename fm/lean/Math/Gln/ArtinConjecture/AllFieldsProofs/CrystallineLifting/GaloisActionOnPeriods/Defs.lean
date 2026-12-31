import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.AdmissibilityOpen
set_option autoImplicit false
open scoped Matrix Polynomial
open Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction
open ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def K0 : PField p := IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

def OverS0 (γ : PadicHodge.Γ p) : Prop := ∀ x ∈ K0 p, γ x = x

open Classical in
def wt {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (γ : PadicHodge.Γ p) (i : Fin N) : ℤ :=
  -h i - if i.val = 0 ∧ OverS0 γ then (w : ℤ) else 0

def IsCrysW {N : ℕ} (𝒦 : PField p) (m : PadicHodge.Γ p → Fin N → ℤ) (V : PadicHodge.LRep p N) : Prop :=
  PadicHodge.Crys 𝒦.fixingSubgroup V ∧ ∀ γ, PadicHodge.HasHT 𝒦.fixingSubgroup V γ (Finset.univ.val.map (m γ))

def DoubledPartialSum {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (i : ℕ) : ℤ := w + 2 * ∑ j : Fin N with j.val < i, h j

variable (p) in
def frobPoly {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) : (PadicAlgCl p)[X] :=
  X ^ N - ∑ i : Fin N, C (a i * (p : PadicAlgCl p) ^ (-DoubledPartialSum h w (i.val + 1))) * X ^ (N - (i.val + 1))

def UnbrokenW {N : ℕ} (𝒦 : PField p) (h : Fin N → ℤ) (w : ℕ) (V : PadicHodge.LRep p N) : Prop :=
  ∃ f A, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f ∧ EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f A ∧ ∀ s ≤ A.charpoly.roots, 0 < s.card →
    s.card < N → ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * (w + 2 * ∑ i : Fin N with i.val < s.card, h i))

def IsTotallyRamifiedCoefficientField (E : PField p) : Prop :=
  FiniteDimensional ℚ_[p] E ∧ K0 p ≤ E ∧ ∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1

def IsDistinguishedParameter {n : ℕ} (E : PField p) (a : Fin (n + 1) → PadicAlgCl p) : Prop :=
  (∀ i, a i ∈ E ∧ ‖a i‖ ≤ 1) ∧ (∀ i : Fin (n + 1), i.val < n → ‖a i‖ < 1) ∧ ‖a (Fin.last n)‖ = 1

def IsCompanionCrystallineRep {N : ℕ} (𝒦₁ E : PField p) (h : Fin N → ℤ) (w : ℕ) (a : Fin N → PadicAlgCl p) (V : PadicHodge.LRep p N) : Prop :=
  (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (V g).val i j ∈ E) ∧ IsCrysW 𝒦₁ (wt h w) V ∧
  (∃ A₀ : Matrix (Fin N) (Fin N) (PadicAlgCl p), (∀ i j, A₀ i j ∈ E) ∧ A₀.charpoly = frobPoly p h w a ∧
    ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup V f (A₀ ^ (f / 2))) ∧
  UnbrokenW 𝒦₁ h w V

def HasApprox (𝒦 : PField p) (κ m : ℕ) : Prop :=
  ∃ u ∈ 𝒦, ∃ r d, PadicHodge.aD p (PadicHodge.tm (PadicHodge.pb p)) - PadicHodge.G.fD p u = (p : PadicHodge.BdRPlus p) ^ m * PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d


section proof
variable {n : ℕ}

def shiftedWeightDifference (h : Fin (n + 1) → ℤ) (w : ℕ) (i : Fin (n + 1)) : ℕ :=
  (h 0 + w - h i - if i.val = 0 then (w : ℤ) else 0).toNat

def shiftedWeightGap (h : Fin (n + 1) → ℤ) (w : ℕ) (i : Fin (n + 1)) : ℕ := (h 0 + w - h i).toNat

def mTop (h : Fin (n + 1) → ℤ) (w : ℕ) : ℕ := (h 0 + w - h (Fin.last n)).toNat

def AreEmbeddingIdempotents (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) : Prop :=
  e₀ * e₀ = e₀ ∧ e₀ + e₁ = 1 ∧ (PadicHodge.mφ p (PadicHodge.OE E)).R e₀ = e₁ ∧
  ∀ (z : PadicHodge.OE E) (ζ : PadicHodge.Fl p), (z : PadicAlgCl p) ^ (p ^ 2 - 1) = 1 → ζ ^ (p ^ 2 - 1) = 1 →
    ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : PadicAlgCl p) : ℂ_[p]) →
    PadicHodge.aR p (PadicHodge.OE E) z * e₀ = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ) * e₀

def FirstRowCompanionMatrix {T : Type} [CommRing T] {N : ℕ} (a : Fin N → T) : Matrix (Fin N) (Fin N) T :=
  Matrix.of fun i j => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0

def IdempotentDiagonalPowerMatrix {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) : Matrix (Fin N) (Fin N) T :=
  x₀ • Matrix.diagonal (fun i => y ^ l₀ i) + x₁ • Matrix.diagonal (fun i => y ^ l₁ i)

def MixedCompanionMatrix {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    Matrix (Fin N) (Fin N) T :=
  (x₀ • FirstRowCompanionMatrix a + x₁ • (1 : Matrix (Fin N) (Fin N) T)) * IdempotentDiagonalPowerMatrix x₀ x₁ y l₀ l₁

def MixedCompanionMatrixAinf (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) :=
  MixedCompanionMatrix e₀ e₁ (PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.xi p)) (fun i => PadicHodge.aR p (PadicHodge.OE E) (a i)) (shiftedWeightDifference h w) (shiftedWeightGap h w)

def CompanionDiagonalPeriodMatrix (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) :=
  MixedCompanionMatrix (PadicHodge.rB p _ e₁) (PadicHodge.rB p _ e₀) (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) (fun i => PadicHodge.rB p _ (PadicHodge.aR p _ (a i))) (shiftedWeightDifference h w) (shiftedWeightGap h w)

def frobeniusIteratePolynomial (E : PField p) (k : ℕ) (q : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X]) : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X] :=
  Polynomial.expand _ (p ^ k) (q.map ((PadicHodge.mφ p (PadicHodge.OE E)).B ^ k : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))

def XnT (E : PField p) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E)
    (k : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X] :=
  ((List.range k).map fun j => (MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map (frobeniusIteratePolynomial E (j + 1))).prod *
    ((((List.range k).map fun j => (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))).prod)⁻¹).map C

def uB (E : PField p) : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) := PadicHodge.rB p _ (PadicHodge.iR p _ (PadicHodge.tm (PadicHodge.pb p)))

def aO (E : PField p) (a : Fin (n + 1) → PadicAlgCl p) (ha : ∀ i, a i ∈ PadicHodge.OE E) : Fin (n + 1) → PadicHodge.OE E :=
  fun i => ⟨a i, ha i⟩

def ActOn (E : PField p) {N : ℕ} (H : Subgroup (PadicHodge.Γ p)) (m : ℕ) (ρ : PadicHodge.Γ p → GL (Fin N) (PadicAlgCl p))
    (M : Matrix (Fin N) (Fin N) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) : Prop :=
  ∀ g ∈ H, ∃ (r : Matrix (Fin N) (Fin N) (PadicHodge.OE E)) (k : ℕ),
    (ρ g).val = ((p : PadicAlgCl p) ^ k)⁻¹ • r.map (fun x => (x : PadicAlgCl p)) ∧
    (PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.iR p (PadicHodge.OE E) (algebraMap ℤ_[p] (PadicHodge.Ainf p) (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p])))) ^ m •
        (M * r.map ((PadicHodge.rB p _).comp (PadicHodge.aR p _))) =
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k • M.map (PadicHodge.mσ (PadicHodge.OE E) g).B
end proof

section nodes
variable (p)
def NAction : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → ℤ) (w : ℕ) (k : ℕ) (𝒦₁ : PField p) (u' : PadicAlgCl p), 1 ≤ n →
    (∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) → FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ → u' ∈ 𝒦₁ →
    ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E) (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E))
      (P P' Xl : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) (Xm : GL (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
      (W W₁ : GL (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) (ι : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
      IsTotallyRamifiedCoefficientField E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) → AreEmbeddingIdempotents E e₀ e₁ → ⇑ι = PadicHodge.iota p _ →
      P.map (PadicHodge.mφ p _).B = P * CompanionDiagonalPeriodMatrix E e₀ e₁ h w a →
      P' * P = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) →
      (P * Xm⁻¹.val).map (PadicHodge.iota p _) =
        W.val * IdempotentDiagonalPowerMatrix (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (shiftedWeightDifference h w) (shiftedWeightGap h w) →
      Xl.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • Xl →
      P.map (PadicHodge.iota p _) * (Xm⁻¹.val.map (PadicHodge.iota p _) *
          (XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u')))) *
          P'.map (PadicHodge.iota p _) * (PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl).map (PadicHodge.iota p _) =
        PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • W₁.val →
      ∃ ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p), PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ ∧
        (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) ∧
        ActOn E 𝒦₁.fixingSubgroup (2 * mTop h w) ρ (P' * (PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl))

end nodes

end ArtinAllFieldsProofs.PeriodGaloisAction
