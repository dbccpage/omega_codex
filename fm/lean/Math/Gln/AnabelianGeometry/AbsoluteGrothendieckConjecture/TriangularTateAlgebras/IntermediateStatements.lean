import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TateAlgebra

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

instance posRad_one (σ : Type) : AbsoluteGrothendieck.SenFunctionGaussPoints.U.posPolyradius (fun _ : σ => (1 : ℝ)) := ⟨fun _ => one_pos⟩

abbrev TA (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (σ : Type) : Type :=
  AbsoluteGrothendieck.SenFunctionGaussPoints.U.polyradiusTateAlgebra₂ K σ (fun _ : σ => (1 : ℝ))

structure Red (K : Type) [NontriviallyNormedField K] where
  k : Type
  [fld : Field k]
  [chr : CharP k p]
  res : K → k
  res_add : ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → res (x + y) = res x + res y
  res_mul : ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → res (x * y) = res x * res y
  res_one : res 1 = 1
  res_eq_zero : ∀ x : K, ‖x‖ ≤ 1 → (res x = 0 ↔ ‖x‖ < 1)
  res_surj : ∀ c : k, ∃ x : K, ‖x‖ ≤ 1 ∧ res x = c

attribute [instance] Red.fld Red.chr

variable {p} in
def IsRed {K : Type} [NontriviallyNormedField K] (r : Red p K) {σ : Type}
    (f : MvPowerSeries σ K) (P : MvPolynomial σ r.k) : Prop :=
  IsInUnitTateAlgebra f ∧ HasIntegralCoeffs₃ f ∧ ∀ I : σ →₀ ℕ, r.res (coeff I f) = MvPolynomial.coeff I P

def lowerDoubledVariables {g : ℕ} (j : Fin g) : Set (Fin g ⊕ Fin g) := {v | Sum.elim id id v < j}

def IsTriangularPolyLaw {k : Type} [Field k] {g : ℕ} (F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k) : Prop :=
  ∀ i : Fin g, F i - MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i) ∈
    MvPolynomial.supported k (lowerDoubledVariables i)

def PrincipalUnitNormalForm : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (g : ℕ) (ps : MvPowerSeries (Fin g) K), ‖(p : K)‖ = (p : ℝ)⁻¹ →
    IsInUnitTateAlgebra ps → constantCoeff ps = 1 → gn (ps - 1) < 1 →
    (∀ y : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra y → y ^ p ≠ ps) →
    ∃ (q f : MvPowerSeries (Fin g) K) (β : K), IsInUnitTateAlgebra q ∧ constantCoeff q = 1 ∧ gn (q - 1) < 1 ∧
      ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1) ∧ ‖β‖ < 1 ∧ IsInUnitTateAlgebra f ∧ constantCoeff f = 0 ∧ gn f = 1 ∧
      (∀ I : Fin g →₀ ℕ, (∀ i : Fin g, p ∣ I i) → ‖coeff I f‖ < 1) ∧
      ps = q ^ p * (1 + C (β ^ p) * f)

def ScaledPthPowerSeries {K : Type} [NontriviallyNormedField K] {σ : Type} (β : K) (z : MvPowerSeries σ K) :
    MvPowerSeries σ K := C ((β ^ p)⁻¹) * ((1 + C β * z) ^ p - 1)

def AdditivePolynomialReduction : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] (σ : Type) [Fintype σ]
    (β : K) (z : MvPowerSeries σ K), ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1) → ‖β‖ < 1 → IsInUnitTateAlgebra z → gn z ≤ 1 →
    IsInUnitTateAlgebra (ScaledPthPowerSeries p β z) ∧ gn (ScaledPthPowerSeries p β z - (z ^ p + C ((p : K) / β ^ (p - 1)) * z)) < 1

def ScaledPthPowerStep : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] (σ : Type) [Fintype σ]
    (β : K) (H u₁ u₂ u₃ : MvPowerSeries σ K), ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1) → ‖β‖ < 1 →
    IsInUnitTateAlgebra H → IsInUnitTateAlgebra u₁ → IsInUnitTateAlgebra u₂ → IsInUnitTateAlgebra u₃ → gn H < 1 → gn u₁ ≤ 1 → gn u₂ ≤ 1 → gn u₃ ≤ 1 →
    (1 + H) ^ p * ((1 + C (β ^ p) * u₁) * (1 + C (β ^ p) * u₂)) = 1 + C (β ^ p) * u₃ →
    ∃ η : MvPowerSeries σ K, IsInUnitTateAlgebra η ∧ gn η ≤ 1 ∧ H = C β * η ∧
      gn (u₃ - u₁ - u₂ - (η ^ p + C ((p : K) / β ^ (p - 1)) * η)) < 1

def CharPPolynomialMapStep : Prop :=
  ∀ (k : Type) [Field k] [CharP k p] (g : ℕ) (F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k)
    (f : MvPolynomial (Fin g) k) (η : MvPolynomial (Fin g ⊕ Fin g) k) (υ : k),
    IsTriangularPolyLaw F →
    (∀ i : Fin g, MvPolynomial.bind₁
      (Sum.elim (fun l : Fin g => (MvPolynomial.X l : MvPolynomial (Fin g) k)) (fun _ : Fin g => 0))
      (F i) = MvPolynomial.X i) →
    f ≠ 0 → (∀ I : Fin g →₀ ℕ, (∀ i : Fin g, p ∣ I i) → MvPolynomial.coeff I f = 0) →
    MvPolynomial.bind₁ F f - MvPolynomial.rename Sum.inl f - MvPolynomial.rename Sum.inr f =
      η ^ p + MvPolynomial.C υ * η →
    ∃ (j : Fin g) (κ : k) (φ : MvPolynomial (Fin g) k), κ ≠ 0 ∧
      f = MvPolynomial.C κ * MvPolynomial.X j + φ ∧
      φ ∈ MvPolynomial.supported k {l : Fin g | l < j} ∧ η ∈ MvPolynomial.supported k (lowerDoubledVariables j)

def TriangularSubstitutionAutomorphism : Prop :=
  ∀ (k : Type) [Field k] (g : ℕ) (j : Fin g) (κ : k) (φ : MvPolynomial (Fin g) k), κ ≠ 0 →
    φ ∈ MvPolynomial.supported k {l : Fin g | l < j} →
    (∀ P : MvPolynomial (Fin g) k, ∃ h : MvPolynomial (Fin g) k,
      P = MvPolynomial.bind₁
        (Function.update MvPolynomial.X j (MvPolynomial.C κ * MvPolynomial.X j + φ)) h) ∧
    ∀ B : MvPolynomial (Fin g) k,
      MvPolynomial.bind₁
        (Function.update MvPolynomial.X j (MvPolynomial.C κ * MvPolynomial.X j + φ)) B =
          MvPolynomial.X j → B = MvPolynomial.C κ⁻¹ * (MvPolynomial.X j - φ)

def PolynomialSpanOverAdditiveSubring : Prop :=
  ∀ (k : Type) [Field k] (g : ℕ) (j : Fin g) (κ υ : k) (φ : MvPolynomial (Fin g) k), κ ≠ 0 →
    φ ∈ MvPolynomial.supported k {l : Fin g | l < j} →
    ∀ P : MvPolynomial (Fin g) k, ∃ h : Fin p → MvPolynomial (Fin g) k,
      P = ∑ l : Fin p, MvPolynomial.X j ^ (l : ℕ) * MvPolynomial.bind₁
        (Function.update MvPolynomial.X j (MvPolynomial.C κ⁻¹ *
          (MvPolynomial.X j ^ p + MvPolynomial.C υ * MvPolynomial.X j - φ))) (h l)

def FreenessStatement : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (r : Red p K)
    (σ ι : Type) [Fintype σ] [Fintype ι] (A : σ → MvPowerSeries σ K) (Ab : σ → MvPolynomial σ r.k)
    (u : ι → MvPowerSeries σ K) (ub : ι → MvPolynomial σ r.k),
    (∀ i : σ, constantCoeff (A i) = 0) → (∀ i : σ, IsRed r (A i) (Ab i)) →
    (∀ l : ι, IsRed r (u l) (ub l)) →
    (∀ P : MvPolynomial σ r.k, ∃ h : ι → MvPolynomial σ r.k,
      P = ∑ l : ι, ub l * MvPolynomial.bind₁ Ab (h l)) →
    ∀ f : MvPowerSeries σ K, IsInUnitTateAlgebra f → ∃ h : ι → MvPowerSeries σ K,
      (∀ l : ι, IsInUnitTateAlgebra (h l) ∧ gn (h l) ≤ gn f) ∧ f = ∑ l : ι, u l * subst A (h l)

def StepProperties : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (g : ℕ) (Z : Fin g → MvPowerSeries (Fin g) K)
    (F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K) (E ps : MvPowerSeries (Fin g) K),
    ‖(p : K)‖ = (p : ℝ)⁻¹ → Coord Z → Law Z F → Tri F →
    constantCoeff E = 1 → addV E = inL E * inR E →
    IsInUnitTateAlgebra ps → gn (ps - 1) < 1 → E ^ p = subst Z ps →
    (∀ y : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra y → E ≠ subst Z y) →
    ∃ (Z' : Fin g → MvPowerSeries (Fin g) K) (F' : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K)
      (A : Fin g → MvPowerSeries (Fin g) K) (j : Fin g) (β : K) (q' e : MvPowerSeries (Fin g) K),
      Coord Z' ∧ Law Z' F' ∧ Tri F' ∧
      (∀ i : Fin g, IsInUnitTateAlgebra (A i) ∧ HasIntegralCoeffs₃ (A i) ∧ constantCoeff (A i) = 0 ∧ Z i = subst Z' (A i)) ∧
      IsInUnitTateAlgebra e ∧ gn e ≤ 1 ∧ E = subst Z' e ∧
      β ≠ 0 ∧ IsInUnitTateAlgebra q' ∧ gn q' ≤ 1 ∧ Z' j = C β⁻¹ * (E * subst Z q' - 1) ∧
      ∀ f : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra f → ∃ h : Fin p → MvPowerSeries (Fin g) K,
        (∀ l : Fin p, IsInUnitTateAlgebra (h l) ∧ gn (h l) ≤ gn f) ∧
        f = ∑ l : Fin p, X j ^ (l : ℕ) * subst A (h l)

def IteratedMulPVanishesModMaximal : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] (g : ℕ)
    (Z : Fin g → MvPowerSeries (Fin g) K) (F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K),
    ‖(p : K)‖ = (p : ℝ)⁻¹ → Coord Z → Law Z F → Tri F →
    ∀ i : Fin g, ∃ f : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra f ∧ gn f < 1 ∧
      subst Z f = scale ((p : K) ^ g) (Z i)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
