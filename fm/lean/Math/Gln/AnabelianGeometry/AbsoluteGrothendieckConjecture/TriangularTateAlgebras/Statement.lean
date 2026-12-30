import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def HasIntegralWittEntries {E : Type} [NormedField E] {h : ℕ} (M : Matrix (Fin h) (Fin h) (WittVector p E)) : Prop :=
  ∀ (i j : Fin h) (n : ℕ), ‖(M i j).coeff n‖ ≤ 1

def FrameExistence : Prop :=
  ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (h : ℕ) (μ : ℕ → WittVector p E) (ξ : WittVector p E)
    (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)),
    (∀ j n : ℕ, ‖(μ j).coeff n‖ ≤ 1) →
    (∀ j : ℕ, (μ j).coeff 0 ≠ 0) →
    Filter.Tendsto (fun j : ℕ => ‖(μ j).coeff 0‖) Filter.atTop (nhds 1) →
    (∀ n : ℕ, ‖(ξ - (p : WittVector p E)).coeff n‖ < 1) →
    (∀ j : ℕ, WittVector.frobenius (μ (j + 1)) = μ j) →
    g 0 = 1 → (∀ j : ℕ, g j * gi j = 1) →
    (∀ i j : ℕ, i ≤ j → HasIntegralWittEntries p (gi i * g j) ∧ HasIntegralWittEntries p (μ i • (gi j * g i))) →
    (∀ j : ℕ, HasIntegralWittEntries p (gi j * (g (j + 1)).map WittVector.frobenius) ∧
      HasIntegralWittEntries p (ξ • ((gi (j + 1)).map WittVector.frobenius * g j))) →
    ∃ f fi : Matrix (Fin h) (Fin h) (WittVector p E), f * fi = 1 ∧
      (∀ j : ℕ, HasIntegralWittEntries p (gi j * f) ∧ HasIntegralWittEntries p (μ j • (fi * g j))) ∧
      HasIntegralWittEntries p (fi * f.map WittVector.frobenius)

section

variable {K : Type} [NontriviallyNormedField K] {h g : ℕ}

def ex [CharZero K] (zp : ℚ_[p] →+* K) (b : Fin g → Fin h → K) (a : Fin h → ℚ_[p]) :
    MvPowerSeries (Fin g) K :=
  (PowerSeries.exp K).subst
    (∑ i : Fin g, MvPowerSeries.C (∑ l : Fin h, zp (a l) * b i l) * MvPowerSeries.X i :
      MvPowerSeries (Fin g) K)

def HasIntegralCoeffs₃ {σ : Type} (f : MvPowerSeries σ K) : Prop :=
  ∀ I : σ →₀ ℕ, ‖MvPowerSeries.coeff I f‖ ≤ 1

def IsInUnitTateAlgebra {σ : Type} (f : MvPowerSeries σ K) : Prop :=
  MvPowerSeries.IsRestricted (fun _ : σ => (1 : ℝ)) f

def gn {σ : Type} (f : MvPowerSeries σ K) : ℝ :=
  MvPowerSeries.gaussNorm (fun a : K => ‖a‖) (fun _ : σ => (1 : ℝ)) f

def Coord (Z : Fin g → MvPowerSeries (Fin g) K) : Prop :=
  (∀ i : Fin g, MvPowerSeries.constantCoeff (Z i) = 0) ∧
    IsUnit (Matrix.of fun i j : Fin g => MvPowerSeries.coeff (Finsupp.single j 1) (Z i)).det

def addV (f : MvPowerSeries (Fin g) K) : MvPowerSeries (Fin g ⊕ Fin g) K :=
  MvPowerSeries.subst (fun i : Fin g =>
    (MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) f

def inL (f : MvPowerSeries (Fin g) K) : MvPowerSeries (Fin g ⊕ Fin g) K :=
  MvPowerSeries.subst (fun i : Fin g =>
    (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K)) f

def inR (f : MvPowerSeries (Fin g) K) : MvPowerSeries (Fin g ⊕ Fin g) K :=
  MvPowerSeries.subst (fun i : Fin g =>
    (MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) f

def both (Z : Fin g → MvPowerSeries (Fin g) K) : Fin g ⊕ Fin g → MvPowerSeries (Fin g ⊕ Fin g) K :=
  Sum.elim (fun i : Fin g => inL (Z i)) (fun i : Fin g => inR (Z i))

def Law (Z : Fin g → MvPowerSeries (Fin g) K) (F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K) : Prop :=
  ∀ i : Fin g, addV (Z i) = MvPowerSeries.subst (both Z) (F i)

def Tri (F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K) : Prop :=
  ∀ i : Fin g, IsInUnitTateAlgebra (F i) ∧ HasIntegralCoeffs₃ (F i) ∧ MvPowerSeries.constantCoeff (F i) = 0 ∧
    ∀ (I : Fin g ⊕ Fin g →₀ ℕ) (j : Fin g), i ≤ j → (I (Sum.inl j) ≠ 0 ∨ I (Sum.inr j) ≠ 0) →
      ‖MvPowerSeries.coeff I
        (F i - MvPowerSeries.X (Sum.inl i) - MvPowerSeries.X (Sum.inr i))‖ < 1

def scale (c : K) (f : MvPowerSeries (Fin g) K) : MvPowerSeries (Fin g) K :=
  MvPowerSeries.subst (fun i : Fin g =>
    (MvPowerSeries.C c * MvPowerSeries.X i : MvPowerSeries (Fin g) K)) f

end

def CurveLogarithmExistence : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [CharZero K] (zp : ℚ_[p] →+* K) (h g : ℕ) (b : Fin g → Fin h → K),
    (∀ x : ℚ_[p], ‖zp x‖ = ‖x‖) → LinearIndependent K b →
    ∃ l : Fin g → MvPowerSeries (Fin g) K, Coord l ∧
      (∀ (j : Fin g) (I : Fin g →₀ ℕ), (∀ (i : Fin g) (n : ℕ), I ≠ Finsupp.single i (p ^ n)) →
        MvPowerSeries.coeff I (l j) = 0) ∧
      (∀ (i : Fin g) (n : ℕ), ∃ o : Fin g → K, (∀ k : Fin g, ‖o k‖ ≤ 1) ∧ ∀ j : Fin g,
        (p : K) ^ n * MvPowerSeries.coeff (Finsupp.single i (p ^ n)) (l j) =
          ∑ k : Fin g, o k * MvPowerSeries.coeff (Finsupp.single k 1) (l j)) ∧
      (∀ a : Fin h → ℤ_[p],
        HasIntegralCoeffs₃ (MvPowerSeries.subst l (ex p zp b fun i : Fin h => (a i : ℚ_[p])))) ∧
      ∀ (τ : Type) [Fintype τ] (z : Fin g → MvPowerSeries τ K),
        (∀ i : Fin g, MvPowerSeries.constantCoeff (z i) = 0) →
        (∀ a : Fin h → ℤ_[p], HasIntegralCoeffs₃ (MvPowerSeries.subst (fun i : Fin g => MvPowerSeries.subst z (l i))
          (ex p zp b fun i : Fin h => (a i : ℚ_[p])))) →
        ∀ i : Fin g, HasIntegralCoeffs₃ (z i)

def DiscStatement : Prop :=
  ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G), W4Norm S →
    ∃ ta : S.Ainf →+* S.PS,
      (∀ (a : padicRationalSpace p S.h) (f : S.PS), ta (S.mono a f) = S.expLin (S.lin a) * f) ∧
      ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
        (∀ x ∈ S.A n ⊤, ta x = 0 → x = 0) ∧
        (∀ x ∈ S.A (n + 1) ⊤, ∃ y ∈ S.A n ⊤, ta y = scale (p : Fr.Cp) (ta x)) ∧
        ∃ (Z : Fin S.g → S.PS) (F : Fin S.g → MvPowerSeries (Fin S.g ⊕ Fin S.g) Fr.Cp),
          Coord Z ∧ Law Z F ∧ Tri F ∧
          (∀ x ∈ S.A n ⊤, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ ta x = MvPowerSeries.subst Z f) ∧
          (∀ f : S.PS, IsInUnitTateAlgebra f → ∃ x ∈ S.A n ⊤, ta x = MvPowerSeries.subst Z f) ∧
          (∀ x ∈ S.A n ⊤, ∀ f : S.PS, IsInUnitTateAlgebra f → ta x = MvPowerSeries.subst Z f → S.snorm x = gn f) ∧
          (∀ i : Fin S.g, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ gn f < 1 ∧
            MvPowerSeries.subst Z f = scale ((p : Fr.Cp) ^ S.g) (Z i))

def LeafExists : Prop :=
  ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G), W4Norm S → S.sDom →
    ∃ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0

end

end AbsoluteGrothendieck.UltrametricPolydiscs
