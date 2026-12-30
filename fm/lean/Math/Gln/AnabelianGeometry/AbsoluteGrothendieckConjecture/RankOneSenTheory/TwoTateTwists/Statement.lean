import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Basic

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.PadicGaloisTowers.Top MvPowerSeries Filter Topology

noncomputable section

open Classical

variable (p : ℕ) [Fact p.Prime]

def isDiagCyclotomicAction (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) : Prop :=
  ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p 2),
    act σ a = ![((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) * a 0,
      (((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * a 1]

def twistEuler (w : ℤ) (f : padicComplexPowerSeries p 2) : padicComplexPowerSeries p 2 :=
  logOneAddX₂ p 0 * (1 + X 0) * pderiv (R := ℂ_[p]) 0 f +
    C (w : ℂ_[p]) * logOneAddX₂ p 1 * (1 + X 1) * pderiv (R := ℂ_[p]) 1 f

def gaussNormTwoVar (r₁ r₂ : ℝ) (f : padicComplexPowerSeries p 2) : ℝ := polyradiusGaussNorm ![r₁, r₂] f

def isTwistSenData (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)) {R : ℕ}
    (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ U 1 = 1 ∧
  (∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (latticeActionSubst p act σ)) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
    ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2)) i j ∈ padicSeriesMaximalIdeal p 2 ^ k) ∧
  (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] 2 r) ∧
  (∀ n, n1 ≤ n → ∀ i j, gaussNormTwoVar p (torsionPointRadius p n) (torsionPointRadius p n) (T i j) ≤ (p : ℝ) ^ ((n : ℝ) + c)) ∧
  ∀ σ ∈ H, cocycleOverPadicComplex p U σ * T.map (inertiaPowerSeriesAction p act σ) = (cocycleOverPadicComplex p U σ).map (twistEuler p w) + T * cocycleOverPadicComplex p U σ

def isBaseLatticeGenerator (a0 : padicRationalSpace p (rankOneTateTwistBase p).h) : Prop :=
  a0 ∈ (rankOneTateTwistBase p).lat 0 ∧ (∀ b ∈ (rankOneTateTwistBase p).lat 0, ∃ t : ℤ_[p], b = (t : ℚ_[p]) • a0) ∧
    (rankOneTateTwistBase p).be a0 = 1

def leafPullback {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L)
    (a0 : padicRationalSpace p (rankOneTateTwistBase p).h) (ze : ℂ_[p]) (f : padicComplexPowerSeries p 2) : (rankOneTateTwistBase p).PS :=
  MvPowerSeries.subst (![Yl.ua a0 - 1, 0] : Fin 2 → (rankOneTateTwistBase p).PS)
    (fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt ![0, ze - 1] f I : padicComplexPowerSeries p 2)

def isCosetSenData {L : LeafData (rankOneTateTwistBase p)} (Yl : leafFunctionData (rankOneTateTwistBase p) L)
    (a0 : padicRationalSpace p (rankOneTateTwistBase p).h) (ze : ℂ_[p]) (n : ℕ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2))
    (D : senModuleData (rankOneTateTwistBase p) L Yl) : Prop :=
  ∃ hR : D.R = R,
    (D.H : Set (padicInertiaSubgroup p)) = {σ | σ ∈ H ∧ isOneModPow p n (inertiaCyclotomicCharVal p σ)} ∧
    (∀ σ ∈ D.H, ∀ i j, D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) =
      leafPullback p Yl a0 ze (cocycleOverPadicComplex p U σ i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = leafPullback p Yl a0 ze (T i j)

def cosetBundleComparison (w : ℤ) : Prop :=
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
  ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L),
  ∀ (n : ℕ) (ze : ℂ_[p]), ze ^ (p ^ n) = 1 →
  ∀ (D : senModuleData (rankOneTateTwistBase p) L Yl) (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
    (N : leafBundle (rankOneTateTwistBase p) L Yl),
    isCosetSenData p Yl a0 ze n H U T D → leafBundleRealizesSenData D C1 C1' N →
  ∀ (D1 : senModuleData (rankOneTateTwistBase p) L Yl) (C2 C2' : Matrix (Fin D1.R) (Fin D1.R) (rankOneTateTwistBase p).PS)
    (N1 : leafBundle (rankOneTateTwistBase p) L Yl),
    isCosetSenData p Yl a0 1 0 H U T D1 → leafBundleRealizesSenData D1 C2 C2' N1 →
  ∀ (XX : Finset ℂ_[p]) (E : ℂ_[p] → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (rankOneTateTwistBase p).PS)
    (mx : ℂ_[p] → ℕ), leafClassDecomposition N XX E mx →
  ∀ (XX1 : Finset ℂ_[p]) (E1 : ℂ_[p] → ℝ → Matrix (Fin N1.B.n) (Fin N1.B.n) (rankOneTateTwistBase p).PS)
    (mx1 : ℂ_[p] → ℕ), leafClassDecomposition N1 XX1 E1 mx1 →
  ∀ y : ℂ_[p], ∑ x ∈ XX.filter (fun x => x - y ∈ leafClassLattice (rankOneTateTwistBase p)), mx x =
    ∑ x ∈ XX1.filter (fun x => x - y ∈ leafClassLattice (rankOneTateTwistBase p)), mx1 x

def cosetBundleComparisonAll : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ w : ℤ, w ≠ 0 → cosetBundleComparison p w

def cosetBundleComparisonNegOne : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → cosetBundleComparison p (-1)

def cosetBundleComparisonTwo : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → cosetBundleComparison p 2

def existsDiagCyclotomicAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (w : ℤ),
  ∃ act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2), isDiagCyclotomicAction p w act

def trivialDataExample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act →
    isTwistSenData p w act (⊤ : Subgroup (padicInertiaSubgroup p)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2))) 0 0 0 ∧
    ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
    ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ) (ze : ℂ_[p]),
      ze ^ (p ^ n) = 1 →
      ∃ D : senModuleData (rankOneTateTwistBase p) L Yl,
        isCosetSenData p Yl a0 ze n ⊤ (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2))) 0 D ∧
        ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
          (N : leafBundle (rankOneTateTwistBase p) L Yl), leafBundleRealizesSenData D C1 C1' N

def cocycleDataX : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (e : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    Continuous e → (∀ σ ∈ H, ∀ τ ∈ H, e (σ * τ) = e σ + inertiaCyclotomicCharVal p σ * e τ) →
    ∃ (T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ),
      isTwistSenData p w act H (fun σ => Matrix.of fun _ _ => onePlusXPadicPow p 0 (e σ)) T n1 c

def cocycleDataY : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (y : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    Continuous y → (∀ σ ∈ H, ∀ τ ∈ H, y (σ * τ) = y σ + ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * y τ) →
    ∃ (T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ),
      isTwistSenData p w act H (fun σ => Matrix.of fun _ _ => onePlusXPadicPow p 1 (y σ)) T n1 c

def existsBaseLatticeGenerator : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ a0 : padicRationalSpace p (rankOneTateTwistBase p).h, isBaseLatticeGenerator p a0

def cocycleDataXOnLeaves : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (e : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    Continuous e → (∀ σ ∈ H, ∀ τ ∈ H, e (σ * τ) = e σ + inertiaCyclotomicCharVal p σ * e τ) →
    ∃ (T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ),
      isTwistSenData p w act H (fun σ => Matrix.of fun _ _ => onePlusXPadicPow p 0 (e σ)) T n1 c ∧
      ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
      ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ) (ze : ℂ_[p]),
        ze ^ (p ^ n) = 1 →
        ∃ D : senModuleData (rankOneTateTwistBase p) L Yl,
          isCosetSenData p Yl a0 ze n H (fun σ => Matrix.of fun _ _ => onePlusXPadicPow p 0 (e σ)) T D ∧
          ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
            (N : leafBundle (rankOneTateTwistBase p) L Yl), leafBundleRealizesSenData D C1 C1' N

def cocycleDataYOnLeaves : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (y : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    Continuous y → (∀ σ ∈ H, ∀ τ ∈ H, y (σ * τ) = y σ + ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * y τ) →
    ∃ (T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ),
      isTwistSenData p w act H (fun σ => Matrix.of fun _ _ => onePlusXPadicPow p 1 (y σ)) T n1 c ∧
      ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
      ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ) (ze : ℂ_[p]),
        ze ^ (p ^ n) = 1 →
        ∃ D : senModuleData (rankOneTateTwistBase p) L Yl,
          isCosetSenData p Yl a0 ze n H (fun σ => Matrix.of fun _ _ => onePlusXPadicPow p 1 (y σ)) T D ∧
          ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
            (N : leafBundle (rankOneTateTwistBase p) L Yl), leafBundleRealizesSenData D C1 C1' N

def powPullbackTwoVar (k : ℕ) (f : padicComplexPowerSeries p 2) : padicComplexPowerSeries p 2 :=
  MvPowerSeries.subst (fun i : Fin 2 => ((1 + X i) ^ (p ^ k) - 1 : padicComplexPowerSeries p 2)) f

def tateAlgebraTwoRadii (n j : ℕ) : Subring (padicComplexPowerSeries p 2) := polyradiusTateAlgebra ℂ_[p] 2 ![torsionPointRadius p n, torsionPointRadius p (n - j)]

def galoisActionOneVar (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] :=
  MvPowerSeries.subst
    (fun _ : Fin 1 => MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p (0 : Fin 1) (inertiaCyclotomicCharVal p σ) - 1))
    (fun I => σ • coeff I f : MvPowerSeries (Fin 1) ℂ_[p])

structure gaussCompletedField (n : ℕ) where
  F : Type
  instNF : NontriviallyNormedField F
  instUltrametric : IsUltrametricDist F
  instCS : CompleteSpace F
  ι : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n) →+* F
  ι_norm : ∀ f, ‖ι f‖ = polyradiusGaussNorm (fun _ => torsionPointRadius p n) (f : MvPowerSeries (Fin 1) ℂ_[p])
  dense : ∀ (y : F) (ε : ℝ), 0 < ε → ∃ a b : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n),
    ι b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε
  cst : ℂ_[p] →+* F
  cst_eq : ∀ a, cst a = ι (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.tateConst (fun _ => torsionPointRadius p n) a)
  act : padicInertiaSubgroup p → F →+* F
  act_norm : ∀ σ x, ‖act σ x‖ = ‖x‖
  act_mul : ∀ σ τ x, act (σ * τ) x = act σ (act τ x)
  act_ι : ∀ σ (f g : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n)),
    (g : MvPowerSeries (Fin 1) ℂ_[p]) = galoisActionOneVar p σ f → act σ (ι f) = ι g
  δ : F →+ F
  δ_mul : ∀ x y, δ (x * y) = x * δ y + y * δ x
  δ_norm : ∀ x, ‖δ x‖ ≤ (torsionPointRadius p n)⁻¹ * ‖x‖
  δ_ι : ∀ f g : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n),
    (g : MvPowerSeries (Fin 1) ℂ_[p]) = (1 + X 0) * pderiv (R := ℂ_[p]) 0 (f : MvPowerSeries (Fin 1) ℂ_[p]) →
    δ (ι f) = ι g
  s_mem : logOneAddX₂ p (0 : Fin 1) ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n)

attribute [instance] gaussCompletedField.instNF gaussCompletedField.instUltrametric gaussCompletedField.instCS

variable {p}

def gaussCompletedField.s {n : ℕ} (Fd : gaussCompletedField p n) : Fd.F := Fd.ι ⟨logOneAddX₂ p (0 : Fin 1), Fd.s_mem⟩

def liftToGaussField {n : ℕ} (Fd : gaussCompletedField p n) (f : padicComplexPowerSeries p 2) : MvPowerSeries (Fin 1) Fd.F := fun J =>
  let g : MvPowerSeries (Fin 1) ℂ_[p] := fun I => coeff (Finsupp.single 0 (I 0) + Finsupp.single 1 (J 0)) f
  if h : g ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n) then Fd.ι ⟨g, h⟩ else 0

abbrev relativeTateAlgebra {n : ℕ} (Fd : gaussCompletedField p n) (j : ℕ) : Subring (MvPowerSeries (Fin 1) Fd.F) :=
  tateAlgebraEqualRadius Fd.F 1 (torsionPointRadius p (n - j))

def coeffwiseDerivationX {n : ℕ} (Fd : gaussCompletedField p n) (f : MvPowerSeries (Fin 1) Fd.F) : MvPowerSeries (Fin 1) Fd.F :=
  fun J => Fd.δ (coeff J f)

def twistDerivation {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) (f : MvPowerSeries (Fin 1) Fd.F) :
    MvPowerSeries (Fin 1) Fd.F :=
  coeffwiseDerivationX Fd f +
    C ((w : Fd.F) * Fd.s⁻¹) * MvPowerSeries.map Fd.cst (logOneAddX₂ p (0 : Fin 1)) * ((1 + X 0) * pderiv (R := Fd.F) 0 f)

def senConnection {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) {R : ℕ} (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2))
    (v : Fin R → MvPowerSeries (Fin 1) Fd.F) : Fin R → MvPowerSeries (Fin 1) Fd.F :=
  fun i => twistDerivation Fd w (v i) + C Fd.s⁻¹ * ∑ l, liftToGaussField Fd (T i l) * v l

def galoisActionY {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) Fd.F) :
    MvPowerSeries (Fin 1) Fd.F :=
  MvPowerSeries.subst
    (fun _ : Fin 1 => MvPowerSeries.map (Fd.cst.comp (rankOneBaseCp p).ι)
      (onePlusXPadicPow p (0 : Fin 1) ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) - 1))
    (fun J => Fd.act σ (coeff J f) : MvPowerSeries (Fin 1) Fd.F)

def cocycleActionVec {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2)) (σ : padicInertiaSubgroup p)
    (v : Fin R → MvPowerSeries (Fin 1) Fd.F) : Fin R → MvPowerSeries (Fin 1) Fd.F :=
  ((cocycleOverPadicComplex p U σ).map (liftToGaussField Fd)).mulVec fun i => galoisActionY Fd w σ (v i)

structure gaussFieldPowMap {m n : ℕ} (Fm : gaussCompletedField p m) (Fn : gaussCompletedField p n) (k : ℕ) where
  π : Fm.F →+* Fn.F
  π_norm : ∀ x, ‖π x‖ = ‖x‖
  π_act : ∀ σ x, π (Fm.act σ x) = Fn.act σ (π x)
  π_ι : ∀ (f : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p m)) (g : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n)),
    (g : MvPowerSeries (Fin 1) ℂ_[p]) = MvPowerSeries.subst
      (fun _ : Fin 1 => ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) ℂ_[p])) (f : MvPowerSeries (Fin 1) ℂ_[p]) →
    π (Fm.ι f) = Fn.ι g

def gaussFieldPowMap.pk {m n k : ℕ} {Fm : gaussCompletedField p m} {Fn : gaussCompletedField p n} (π : gaussFieldPowMap Fm Fn k)
    (f : MvPowerSeries (Fin 1) Fm.F) : MvPowerSeries (Fin 1) Fn.F :=
  MvPowerSeries.subst (fun _ : Fin 1 => ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) Fn.F))
    (MvPowerSeries.map π.π f)

variable (p)

def existsGaussField : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ n : ℕ, Nonempty (gaussCompletedField p n)

def existsGaussFieldPowMap : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ m n : ℕ, m ≤ n →
  ∃ (Fm : gaussCompletedField p m) (Fn : gaussCompletedField p n), Nonempty (gaussFieldPowMap Fm Fn (n - m))

def twoTateTwistsAffinoidEstimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (G2 : Subgroup (padicInertiaSubgroup p)), IsOpen (G2 : Set (padicInertiaSubgroup p)) → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
  ∃ e : ℕ, ∀ j : ℕ, ∃ m0 : ℕ, ∀ m n : ℕ, m0 ≤ m → m < n →
  ∀ (Fm : gaussCompletedField p m) (Fn : gaussCompletedField p n) (π : gaussFieldPowMap Fm Fn (n - m)),
  ∀ (ka : ℂ_[p]), ka ≠ 0 → ∀ φ ∈ relativeTateAlgebra Fn j,
    polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) φ ≤ ‖ka‖ →
    (∀ σ ∈ G2, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) (galoisActionY Fn w σ φ - φ) ≤ ε * ‖ka‖) →
    ∃ a ∈ relativeTateAlgebra Fm j, ∃ b ∈ relativeTateAlgebra Fm j,
      polyradiusGaussNorm (fun _ => torsionPointRadius p (m - j)) a ≤ 1 ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p (m - j)) b = 1 ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j))
        ((C (Fn.cst ka)⁻¹ * φ) ^ (p ^ e) * π.pk b - π.pk a) ≤ (p : ℝ)⁻¹

def onePlusYPowDistinguished : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k i : ℕ),
    PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ k) - 1) =
      (if i = 0 then 0 else ((p ^ k).choose i : ℤ_[p])) ∧
    (0 < i → i < p ^ k → (p : ℤ_[p]) ∣ ((p ^ k).choose i : ℤ_[p]))

def tateBinomialBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (jK : ℂ_[p] →+* K), (∀ a, ‖jK a‖ = ‖a‖) → ∀ (n k : ℕ), k ≤ n →
  ∀ f ∈ tateAlgebraEqualRadius K 1 (torsionPointRadius p n),
  ∃ g : Fin (p ^ k) → MvPowerSeries (Fin 1) K,
    (∀ i, g i ∈ tateAlgebraEqualRadius K 1 (torsionPointRadius p (n - k))) ∧
    f = ∑ i, MvPowerSeries.subst (fun _ : Fin 1 => ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) K))
        (g i) * X 0 ^ (i : ℕ) ∧
    polyradiusGaussNorm (fun _ => torsionPointRadius p n) f =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => polyradiusGaussNorm (fun _ => torsionPointRadius p (n - k)) (g i) * torsionPointRadius p n ^ (i : ℕ))

def latticeLemmaOneVar : Prop := AbsoluteGrothendieck.PadicPeriodAnalysis.Lat.tateLatticeLemma

def mapMatrixColumns {R' : Type*} {m : ℕ} (L : (Fin m → R') → (Fin m → R')) (e : Matrix (Fin m) (Fin m) R') :
    Matrix (Fin m) (Fin m) R' :=
  Matrix.of fun r i => L (fun l => e l i) r

variable {p} in
def normalizedConnectionOperator {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) {m : ℕ} (Γ : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) Fd.F))
    (x : ℂ_[p]) (la : Fd.F) (v : Fin m → MvPowerSeries (Fin 1) Fd.F) : Fin m → MvPowerSeries (Fin 1) Fd.F :=
  fun i => C la⁻¹ * (twistDerivation Fd w (v i) + ∑ l, Γ i l * v l - C (Fd.cst x) * v i)

def relativeTateLatticeLemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (n j : ℕ) (Fd : gaussCompletedField p n) (m : ℕ)
    (Γ : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) Fd.F)) (x : ℂ_[p]) (la : Fd.F) (ε0 : ℝ),
    (∀ i l, Γ i l ∈ relativeTateAlgebra Fd j) → la ≠ 0 → ε0 < 1 →
    (∀ g ∈ relativeTateAlgebra Fd j, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) (twistDerivation Fd w g) ≤
      ε0 * ‖la‖ * polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) g) →
    (∃ r C0 : ℝ, r < 1 ∧ ∀ v : Fin m → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j) →
      (∀ i, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) (v i) ≤ 1) →
      ∀ (k : ℕ) (i : Fin m), polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) ((normalizedConnectionOperator Fd w Γ x la)^[k] v i) ≤
        C0 * r ^ k) →
    ∃ e e' : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) Fd.F),
      (∀ i l, e i l ∈ relativeTateAlgebra Fd j) ∧ (∀ i l, e' i l ∈ relativeTateAlgebra Fd j) ∧ e * e' = 1 ∧
      (∀ j', j ≤ j' → ∀ i l, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j'))
        ((e' * mapMatrixColumns (normalizedConnectionOperator Fd w Γ x la) e) i l) ≤ 1) ∧
      ∀ f f' : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) Fd.F),
        (∀ i l, f i l ∈ relativeTateAlgebra Fd j) → (∀ i l, f' i l ∈ relativeTateAlgebra Fd j) → f * f' = 1 →
        (∀ i l, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) ((f' * mapMatrixColumns (normalizedConnectionOperator Fd w Γ x la) f) i l) ≤ 1) →
        ∀ k, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j))
          ((e' * mapMatrixColumns (normalizedConnectionOperator Fd w Γ x la) e).charpoly.coeff k -
            (f' * mapMatrixColumns (normalizedConnectionOperator Fd w Γ x la) f).charpoly.coeff k) ≤ ε0

def connectionSplitting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ (xs : Fin R → ℂ_[p]) (n0 : ℕ), (∀ n, n0 ≤ n → ∀ Fd : gaussCompletedField p n,
    ∃ V V' : Matrix (Fin R) (Fin R) Fd.F, V * V' = 1 ∧ ∀ i r,
      Fd.δ (V r i) + Fd.s⁻¹ * ∑ l, MvPowerSeries.constantCoeff (liftToGaussField Fd (T r l)) * V l i =
        Fd.cst (xs i) * V r i) →
  ∃ (G2 : Subgroup (padicInertiaSubgroup p)) (j n2 : ℕ) (XX : Finset ℂ_[p]),
    IsOpen (G2 : Set (padicInertiaSubgroup p)) ∧ G2 ≤ H ∧ (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → (p : ℝ) < ‖x - y‖) ∧
    ∀ n, n2 ≤ n → ∀ Fd : gaussCompletedField p n,
    ∃ e : ℂ_[p] → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F),
      (∀ x ∈ XX, ∀ i l, e x i l ∈ relativeTateAlgebra Fd j) ∧
      (∀ x ∈ XX, e x * e x = e x) ∧ (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → e x * e y = 0) ∧
      ∑ x ∈ XX, e x = 1 ∧
      (∀ x ∈ XX, ∀ v : Fin R → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j) →
        senConnection Fd w T ((e x).mulVec v) = (e x).mulVec (senConnection Fd w T v)) ∧
      (∀ x ∈ XX, ∀ σ ∈ G2, ∀ v : Fin R → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j) →
        cocycleActionVec Fd w U σ ((e x).mulVec v) = (e x).mulVec (cocycleActionVec Fd w U σ v)) ∧
      ∀ x ∈ XX, ∀ v : Fin R → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j) →
        (e x).mulVec v = v → ∀ μ' : ℝ, (p : ℝ) < μ' → ∃ C0 : ℝ, ∀ (k : ℕ) (i : Fin R),
          polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j))
            (((fun u => senConnection Fd w T u - fun l => C (Fd.cst x) * u l)^[k] v) i) ≤ C0 * μ' ^ k

def powPullbackXPadicInt (J : ℕ) (f : padicIntMvPowerSeries p 2) : padicIntMvPowerSeries p 2 :=
  MvPowerSeries.subst (![(1 + X 0) ^ (p ^ J) - 1, X 1] : Fin 2 → padicIntMvPowerSeries p 2) f

def powPullbackXCp (J : ℕ) (f : padicComplexPowerSeries p 2) : padicComplexPowerSeries p 2 :=
  MvPowerSeries.subst (![(1 + X 0) ^ (p ^ J) - 1, X 1] : Fin 2 → padicComplexPowerSeries p 2) f

def pushforwardBasisMatrix (J R : ℕ) : Matrix (Fin R) (Fin (p ^ J * R)) (padicComplexPowerSeries p 2) := fun r k =>
  if r = (finProdFinEquiv.symm k).2 then (1 + X 0) ^ ((finProdFinEquiv.symm k).1 : ℕ) else 0

def senDataPushforward : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ J : ℕ, ∃ (UJ : padicInertiaSubgroup p → Matrix (Fin (p ^ J * R)) (Fin (p ^ J * R)) (padicIntMvPowerSeries p 2))
    (TJ : Matrix (Fin (p ^ J * R)) (Fin (p ^ J * R)) (padicComplexPowerSeries p 2)) (nJ : ℕ) (cJ : ℝ),
    isTwistSenData p w act H UJ TJ nJ cJ ∧
    (∀ σ ∈ H, cocycleOverPadicComplex p U σ * (pushforwardBasisMatrix p J R).map (inertiaPowerSeriesAction p act σ) =
      pushforwardBasisMatrix p J R * (cocycleOverPadicComplex p UJ σ).map (powPullbackXCp p J)) ∧
    (pushforwardBasisMatrix p J R).map (twistEuler p w) + T * pushforwardBasisMatrix p J R = pushforwardBasisMatrix p J R * TJ.map (powPullbackXCp p J)

def idempotentTraceConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n j m : ℕ) (Fd : gaussCompletedField p n) (e : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) Fd.F)),
    (∀ i l, e i l ∈ relativeTateAlgebra Fd j) → e * e = e → ∃ k : ℕ, e.trace = (k : MvPowerSeries (Fin 1) Fd.F)

def multiplicityAgreement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (β : ℂ_[p]) (XX XX1 : Finset ℂ_[p]) (mx mx1 : ℂ_[p] → ℕ) (mu : ℕ → ℝ),
    Tendsto mu atTop (𝓝 0) → (∀ j, 0 < mu j) →
    (∀ j y, ∑ x ∈ XX.filter (fun x => ∃ t : ℤ_[p], ‖x - y - (t : ℂ_[p]) * β‖ ≤ mu j), mx x =
      ∑ x ∈ XX1.filter (fun x => ∃ t : ℤ_[p], ‖x - y - (t : ℂ_[p]) * β‖ ≤ mu j), mx1 x) →
    ∀ y, ∑ x ∈ XX.filter (fun x => ∃ t : ℤ_[p], x - y = (t : ℂ_[p]) * β), mx x =
      ∑ x ∈ XX1.filter (fun x => ∃ t : ℤ_[p], x - y = (t : ℂ_[p]) * β), mx1 x


def taylorShiftY (ze : ℂ_[p]) (f : padicComplexPowerSeries p 2) : padicComplexPowerSeries p 2 :=
  fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt ![0, ze - 1] f I

def hasCentreAt {R : ℕ} (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (ze : ℂ_[p]) (xs : Fin R → ℂ_[p])
    (n0 : ℕ) : Prop :=
  ∀ n, n0 ≤ n → ∀ Fd : gaussCompletedField p n,
    ∃ V V' : Matrix (Fin R) (Fin R) Fd.F, V * V' = 1 ∧ ∀ i r,
      Fd.δ (V r i) + Fd.s⁻¹ * ∑ l, MvPowerSeries.constantCoeff (liftToGaussField Fd (taylorShiftY p ze (T r l))) * V l i =
        Fd.cst (xs i) * V r i

def centreFromLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
  ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L),
  ∀ (n : ℕ) (ze : ℂ_[p]), ze ^ (p ^ n) = 1 →
  ∀ (D : senModuleData (rankOneTateTwistBase p) L Yl) (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
    (N : leafBundle (rankOneTateTwistBase p) L Yl),
    isCosetSenData p Yl a0 ze n H U T D → leafBundleRealizesSenData D C1 C1' N →
  ∀ (XX : Finset ℂ_[p]) (E : ℂ_[p] → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (rankOneTateTwistBase p).PS)
    (mx : ℂ_[p] → ℕ), leafClassDecomposition N XX E mx →
  ∃ (xs : Fin R → ℂ_[p]) (n0 : ℕ), hasCentreAt p T ze xs n0 ∧
    ∀ y : ℂ_[p], (Finset.univ.filter (fun i => xs i - y ∈ leafClassLattice (rankOneTateTwistBase p))).card =
      ∑ x ∈ XX.filter (fun x => x - y ∈ leafClassLattice (rankOneTateTwistBase p)), mx x

def centreOfPushforward : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (R : ℕ) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (ze : ℂ_[p]) (xs : Fin R → ℂ_[p]) (n0 J : ℕ),
    hasCentreAt p T ze xs n0 → (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i l, T i l ∈ tateAlgebraEqualRadius ℂ_[p] 2 r) →
  ∀ TJ : Matrix (Fin (p ^ J * R)) (Fin (p ^ J * R)) (padicComplexPowerSeries p 2),
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i l, TJ i l ∈ tateAlgebraEqualRadius ℂ_[p] 2 r) →
    (pushforwardBasisMatrix p J R).map (twistEuler p w) + T * pushforwardBasisMatrix p J R = pushforwardBasisMatrix p J R * TJ.map (powPullbackXCp p J) →
  ∃ n0' : ℕ, hasCentreAt p TJ ze
    (fun k => ((p : ℂ_[p]) ^ J)⁻¹ * (xs (finProdFinEquiv.symm k).2 + ((finProdFinEquiv.symm k).1 : ℕ))) n0'


def tateBinomialBasisAllDecomp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (jK : ℂ_[p] →+* K), (∀ a, ‖jK a‖ = ‖a‖) → ∀ (n k : ℕ), k ≤ n →
  ∀ g : Fin (p ^ k) → MvPowerSeries (Fin 1) K, (∀ i, g i ∈ tateAlgebraEqualRadius K 1 (torsionPointRadius p (n - k))) →
    polyradiusGaussNorm (fun _ => torsionPointRadius p n)
        (∑ i, MvPowerSeries.subst (fun _ : Fin 1 => ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) K))
          (g i) * X 0 ^ (i : ℕ)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => polyradiusGaussNorm (fun _ => torsionPointRadius p (n - k)) (g i) * torsionPointRadius p n ^ (i : ℕ))

variable {p} in
def matrixConnection {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) {R : ℕ}
    (Ga : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F))
    (v : Fin R → MvPowerSeries (Fin 1) Fd.F) : Fin R → MvPowerSeries (Fin 1) Fd.F :=
  fun i => twistDerivation Fd w (v i) + ∑ l, Ga i l * v l

variable {p} in
def semilinearMatrixAction₂ {n : ℕ} (Fd : gaussCompletedField p n) (w : ℤ) {R : ℕ}
    (Ut : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F)) (σ : padicInertiaSubgroup p)
    (v : Fin R → MvPowerSeries (Fin 1) Fd.F) : Fin R → MvPowerSeries (Fin 1) Fd.F :=
  Ut.mulVec fun i => galoisActionY Fd w σ (v i)

variable {p} in
def evalYAtSubOne {n : ℕ} (Fd : gaussCompletedField p n) (ze : ℂ_[p]) (f : MvPowerSeries (Fin 1) Fd.F) : Fd.F :=
  ∑' k : ℕ, coeff (Finsupp.single 0 k) f * Fd.cst (ze - 1) ^ k

def isConnectionFamily (w : ℤ) (H : Subgroup (padicInertiaSubgroup p)) (R j0 : ℕ) (la0 : ℝ) (xs : Fin R → ℂ_[p]) (n0 : ℕ)
    (Ga : (n : ℕ) → (Fd : gaussCompletedField p n) → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F))
    (Ut : (n : ℕ) → (Fd : gaussCompletedField p n) → padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F)) :
    Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ n, n0 ≤ n → ∀ Fd : gaussCompletedField p n,
    (∀ i l, Ga n Fd i l ∈ relativeTateAlgebra Fd j0) ∧
    (∀ i l, polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j0)) (Ga n Fd i l) ≤ la0) ∧
    (∀ σ ∈ H, (∀ i l, Ut n Fd σ i l ∈ relativeTateAlgebra Fd j0) ∧
      ∃ Ut' : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F),
        (∀ i l, Ut' i l ∈ relativeTateAlgebra Fd j0) ∧ Ut n Fd σ * Ut' = 1) ∧
    (∀ σ ∈ H, ∀ v : Fin R → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j0) →
      matrixConnection Fd w (Ga n Fd) (semilinearMatrixAction₂ Fd w (Ut n Fd σ) σ v) =
        fun i => C (Fd.cst ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℂ_[p])) *
          semilinearMatrixAction₂ Fd w (Ut n Fd σ) σ (matrixConnection Fd w (Ga n Fd) v) i) ∧
    ∃ V V' : Matrix (Fin R) (Fin R) Fd.F, V * V' = 1 ∧ ∀ r i,
      Fd.δ (V r i) + ∑ l, MvPowerSeries.constantCoeff (Ga n Fd r l) * V l i = V r i * Fd.cst (xs i)

def hasFamilyCentreAt {R : ℕ}
    (Ga : (n : ℕ) → (Fd : gaussCompletedField p n) → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F))
    (ze : ℂ_[p]) (xs : Fin R → ℂ_[p]) (n0 : ℕ) : Prop :=
  ∀ n, n0 ≤ n → ∀ Fd : gaussCompletedField p n,
    ∃ V V' : Matrix (Fin R) (Fin R) Fd.F, V * V' = 1 ∧ ∀ r i,
      Fd.δ (V r i) + ∑ l, evalYAtSubOne Fd ze (Ga n Fd r l) * V l i = V r i * Fd.cst (xs i)

def familySplitting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (R j0 : ℕ) (la0 : ℝ) (xs : Fin R → ℂ_[p]) (n0 : ℕ)
    (Ga : (n : ℕ) → (Fd : gaussCompletedField p n) → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F))
    (Ut : (n : ℕ) → (Fd : gaussCompletedField p n) → padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F)),
    isConnectionFamily p w H R j0 la0 xs n0 Ga Ut →
  ∃ (j n2 : ℕ) (XX : Finset ℂ_[p]), j0 ≤ j ∧ (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → (p : ℝ) < ‖x - y‖) ∧
    ∀ n, n2 ≤ n → ∀ Fd : gaussCompletedField p n,
    ∃ e : ℂ_[p] → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F),
      (∀ x ∈ XX, ∀ i l, e x i l ∈ relativeTateAlgebra Fd j) ∧
      (∀ x ∈ XX, e x * e x = e x) ∧ (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → e x * e y = 0) ∧
      ∑ x ∈ XX, e x = 1 ∧
      (∀ x ∈ XX, ∀ v : Fin R → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j) →
        matrixConnection Fd w (Ga n Fd) ((e x).mulVec v) = (e x).mulVec (matrixConnection Fd w (Ga n Fd) v)) ∧
      ∀ x ∈ XX, ∀ v : Fin R → MvPowerSeries (Fin 1) Fd.F, (∀ i, v i ∈ relativeTateAlgebra Fd j) →
        (e x).mulVec v = v → ∀ μ' : ℝ, (p : ℝ) < μ' → ∃ C0 : ℝ, ∀ (k : ℕ) (i : Fin R),
          polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j))
            (((fun u => matrixConnection Fd w (Ga n Fd) u - fun l => C (Fd.cst x) * u l)^[k] v) i) ≤ C0 * μ' ^ k

def familyOfSenData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ (xs : Fin R → ℂ_[p]) (n0 : ℕ), hasCentreAt p T 1 xs n0 →
  ∃ (j0 n0' : ℕ) (la0 : ℝ), isConnectionFamily p w H R j0 la0 xs n0'
      (fun _ Fd => (T.map (liftToGaussField Fd)).map (fun f => C Fd.s⁻¹ * f))
      (fun _ Fd σ => (cocycleOverPadicComplex p U σ).map (liftToGaussField Fd)) ∧
    ∀ (ze : ℂ_[p]) (xz : Fin R → ℂ_[p]) (nz : ℕ), ‖ze - 1‖ < 1 → hasCentreAt p T ze xz nz →
      ∃ nz' : ℕ, hasFamilyCentreAt p (fun _ Fd => (T.map (liftToGaussField Fd)).map (fun f => C Fd.s⁻¹ * f)) ze xz nz'

def existsGaussFieldAbove : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m n : ℕ), m ≤ n →
  ∀ Fm : gaussCompletedField p m, ∃ Fn : gaussCompletedField p n, Nonempty (gaussFieldPowMap Fm Fn (n - m))

def existsGaussFieldBelow : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m n : ℕ), m ≤ n →
  ∀ Fn : gaussCompletedField p n, ∃ Fm : gaussCompletedField p m, Nonempty (gaussFieldPowMap Fm Fn (n - m))

variable {p} in
def onePlusXPowInField {n : ℕ} (Fd : gaussCompletedField p n) (a : ℕ) : Fd.F :=
  MvPowerSeries.constantCoeff (liftToGaussField Fd ((1 + X 0) ^ a : padicComplexPowerSeries p 2))

def gaussFieldPushforwardCompat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ J : ℕ, ∃ CJ : ℝ, ∀ (m : ℕ) (Fm : gaussCompletedField p m)
    (Fn : gaussCompletedField p (m + J)) (π : gaussFieldPowMap Fm Fn J),
    (∀ x, Fn.δ (π.π x) = (p : Fn.F) ^ J * π.π (Fm.δ x)) ∧
    Fn.s = ((p : Fn.F) ^ J)⁻¹ * π.π Fm.s ∧
    (∀ (w : ℤ) (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) Fm.F),
      MvPowerSeries.map π.π (galoisActionY Fm w σ f) = galoisActionY Fn w σ (MvPowerSeries.map π.π f)) ∧
    ∀ x : Fn.F, (∃! c : Fin (p ^ J) → Fm.F, x = ∑ a : Fin (p ^ J), onePlusXPowInField Fn (a : ℕ) * π.π (c a)) ∧
      ∀ c : Fin (p ^ J) → Fm.F, x = ∑ a : Fin (p ^ J), onePlusXPowInField Fn (a : ℕ) * π.π (c a) →
        ∀ a, ‖c a‖ ≤ CJ * ‖x‖

def familyPushforward : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (R j0 : ℕ) (la0 : ℝ) (xs : Fin R → ℂ_[p]) (n0 : ℕ)
    (Ga : (n : ℕ) → (Fd : gaussCompletedField p n) → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F))
    (Ut : (n : ℕ) → (Fd : gaussCompletedField p n) → padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) Fd.F)),
    isConnectionFamily p w H R j0 la0 xs n0 Ga Ut → ∀ J : ℕ,
  ∃ (H' : Subgroup (padicInertiaSubgroup p)) (la0' : ℝ) (n0' : ℕ)
    (Ga' : (n : ℕ) → (Fd : gaussCompletedField p n) → Matrix (Fin (p ^ J * R)) (Fin (p ^ J * R)) (MvPowerSeries (Fin 1) Fd.F))
    (Ut' : (n : ℕ) → (Fd : gaussCompletedField p n) → padicInertiaSubgroup p →
      Matrix (Fin (p ^ J * R)) (Fin (p ^ J * R)) (MvPowerSeries (Fin 1) Fd.F)),
    isConnectionFamily p w H' (p ^ J * R) j0 la0'
      (fun k => ((p : ℂ_[p]) ^ J)⁻¹ * (xs (finProdFinEquiv.symm k).2 + ((finProdFinEquiv.symm k).1 : ℕ))) n0' Ga' Ut' ∧
    ∀ (ze : ℂ_[p]) (xz : Fin R → ℂ_[p]) (nz : ℕ), ‖ze - 1‖ < 1 → hasFamilyCentreAt p Ga ze xz nz →
      ∃ nz' : ℕ, hasFamilyCentreAt p Ga' ze
        (fun k => ((p : ℂ_[p]) ^ J)⁻¹ * (xz (finProdFinEquiv.symm k).2 + ((finProdFinEquiv.symm k).1 : ℕ))) nz'


def coboundaryDataX : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • lam) - lam) →
    ∃ (n1 : ℕ) (c : ℝ), isTwistSenData p w act H (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p 0 (e σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
      (Matrix.of fun _ _ => C lam * logOneAddX₂ p 0 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) n1 c

def coboundaryDataY : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (y : padicInertiaSubgroup p → ℤ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, (rankOneBaseCp p).ι (y σ) =
      (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * (σ • lam) - lam) →
    ∃ (n1 : ℕ) (c : ℝ), isTwistSenData p w act H (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p 1 (y σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
      (Matrix.of fun _ _ => C ((w : ℂ_[p]) * lam) * logOneAddX₂ p 1 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) n1 c

def coboundaryDataXOnLeaves : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • lam) - lam) →
    ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
    ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ) (ze : ℂ_[p]),
      ze ^ (p ^ n) = 1 →
      ∃ D : senModuleData (rankOneTateTwistBase p) L Yl,
        isCosetSenData p Yl a0 ze n H (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p 0 (e σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
          (Matrix.of fun _ _ => C lam * logOneAddX₂ p 0 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) D ∧
        ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
          (N : leafBundle (rankOneTateTwistBase p) L Yl), leafBundleRealizesSenData D C1 C1' N

def coboundaryDataYOnLeaves : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (y : padicInertiaSubgroup p → ℤ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, (rankOneBaseCp p).ι (y σ) =
      (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * (σ • lam) - lam) →
    ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
    ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L) (n : ℕ) (ze : ℂ_[p]),
      ze ^ (p ^ n) = 1 →
      ∃ D : senModuleData (rankOneTateTwistBase p) L Yl,
        isCosetSenData p Yl a0 ze n H (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p 1 (y σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
          (Matrix.of fun _ _ => C ((w : ℂ_[p]) * lam) * logOneAddX₂ p 1 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) D ∧
        ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (rankOneTateTwistBase p).PS)
          (N : leafBundle (rankOneTateTwistBase p) L Yl), leafBundleRealizesSenData D C1 C1' N


def existsLeafToGaussFieldMap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (a0 : padicRationalSpace p (rankOneTateTwistBase p).h), isBaseLatticeGenerator p a0 →
  ∀ (L : LeafData (rankOneTateTwistBase p)) (Yl : leafFunctionData (rankOneTateTwistBase p) L),
  ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ Fd : gaussCompletedField p n,
  ∃ (φ : (rankOneTateTwistBase p).A (n + 1) ⊤ →+* Fd.F) (C0 : ℝ),
    (∀ (c : ℂ_[p]) (h : (rankOneTateTwistBase p).mono 0 (MvPowerSeries.C c) ∈ (rankOneTateTwistBase p).A (n + 1) ⊤),
      φ ⟨_, h⟩ = Fd.cst c) ∧
    (∀ x : (rankOneTateTwistBase p).A (n + 1) ⊤, ‖φ x‖ ≤ C0 * (rankOneTateTwistBase p).snorm x) ∧
    (∀ (x : (rankOneTateTwistBase p).A (n + 1) ⊤) (h : Yl.dA (n + 1) x ∈ (rankOneTateTwistBase p).A (n + 1) ⊤),
      Fd.δ (φ x) = φ ⟨_, h⟩) ∧
    (∀ h : Yl.jt (n + 1) Yl.sF ∈ (rankOneTateTwistBase p).A (n + 1) ⊤, φ ⟨_, h⟩ = Fd.s) ∧
    (∀ h : Yl.jt (n + 1) (Yl.ua a0) ∈ (rankOneTateTwistBase p).A (n + 1) ⊤,
      φ ⟨_, h⟩ = Fd.ι ⟨1 + X 0, Subring.add_mem _ (Subring.one_mem _)
        (by rw [MvPowerSeries.X_def]; exact MvPowerSeries.isRestricted_monomial _ _ _)⟩)


def standardLeafPullback (ze : ℂ_[p]) (f : padicComplexPowerSeries p 2) : (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS :=
  MvPowerSeries.subst (![X 0, 0] : Fin 2 → (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt ![0, ze - 1] f I : padicComplexPowerSeries p 2)

def isStandardCosetSenData (hp3 : 3 ≤ p) (ze : ℂ_[p]) (n : ℕ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2))
    (D : senModuleData (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3)) : Prop :=
  ∃ hR : D.R = R,
    (D.H : Set (padicInertiaSubgroup p)) = {σ | σ ∈ H ∧ isOneModPow p n (inertiaCyclotomicCharVal p σ)} ∧
    (∀ σ ∈ D.H, ∀ i j, D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = standardLeafPullback p ze (cocycleOverPadicComplex p U σ i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = standardLeafPullback p ze (T i j)

def standardCosetComparison (hp3 : 3 ≤ p) (w : ℤ) : Prop :=
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ (n : ℕ) (ze : ℂ_[p]), ze ^ (p ^ n) = 1 →
  ∀ (D : senModuleData (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3))
    (C1 C1' : Matrix (Fin D.R) (Fin D.R) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (N : leafBundle (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3)),
    isStandardCosetSenData p hp3 ze n H U T D → leafBundleRealizesSenData D C1 C1' N →
  ∀ (D1 : senModuleData (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3))
    (C2 C2' : Matrix (Fin D1.R) (Fin D1.R) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (N1 : leafBundle (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3)),
    isStandardCosetSenData p hp3 1 0 H U T D1 → leafBundleRealizesSenData D1 C2 C2' N1 →
  ∀ (XX : Finset ℂ_[p]) (E : ℂ_[p] → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (mx : ℂ_[p] → ℕ), leafClassDecomposition N XX E mx →
  ∀ (XX1 : Finset ℂ_[p]) (E1 : ℂ_[p] → ℝ → Matrix (Fin N1.B.n) (Fin N1.B.n) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (mx1 : ℂ_[p] → ℕ), leafClassDecomposition N1 XX1 E1 mx1 →
  ∀ y : ℂ_[p], ∑ x ∈ XX.filter (fun x => x - y ∈ leafClassLattice (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p)), mx x =
    ∑ x ∈ XX1.filter (fun x => x - y ∈ leafClassLattice (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p)), mx1 x

def standardCosetComparisonNegOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p), standardCosetComparison p hp3 (-1)

def standardCosetComparisonTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p), standardCosetComparison p hp3 2

def centreFromStandardLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (w : ℤ), w ≠ 0 →
  ∀ (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)), isDiagCyclotomicAction p w act →
  ∀ (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p 2))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p 2)) (n1 : ℕ) (c : ℝ), isTwistSenData p w act H U T n1 c →
  ∀ (n : ℕ) (ze : ℂ_[p]), ze ^ (p ^ n) = 1 →
  ∀ (D : senModuleData (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3))
    (C1 C1' : Matrix (Fin D.R) (Fin D.R) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (N : leafBundle (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3)),
    isStandardCosetSenData p hp3 ze n H U T D → leafBundleRealizesSenData D C1 C1' N →
  ∀ (XX : Finset ℂ_[p]) (E : ℂ_[p] → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
    (mx : ℂ_[p] → ℕ), leafClassDecomposition N XX E mx →
  ∃ (xs : Fin R → ℂ_[p]) (n0 : ℕ), hasCentreAt p T ze xs n0 ∧
    ∀ y : ℂ_[p], (Finset.univ.filter (fun i => xs i - y ∈ leafClassLattice (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p))).card =
      ∑ x ∈ XX.filter (fun x => x - y ∈ leafClassLattice (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p)), mx x

def coboundaryDataXStandardLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (e : padicInertiaSubgroup p → ℤ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, (rankOneBaseCp p).ι (e σ) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * (σ • lam) - lam) →
    ∀ (n : ℕ) (ze : ℂ_[p]), ze ^ (p ^ n) = 1 →
      ∃ D : senModuleData (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3),
        isStandardCosetSenData p hp3 ze n H
          (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p 0 (e σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
          (Matrix.of fun _ _ => C lam * logOneAddX₂ p 0 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) D ∧
        ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
          (N : leafBundle (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3)),
          leafBundleRealizesSenData D C1 C1' N

def coboundaryDataYStandardLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (w : ℤ) (act : padicInertiaSubgroup p →* (padicRationalSpace p 2 ≃ₗ[ℚ_[p]] padicRationalSpace p 2)),
    isDiagCyclotomicAction p w act → ∀ (H : Subgroup (padicInertiaSubgroup p)) (lam : ℂ_[p]) (y : padicInertiaSubgroup p → ℤ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, (rankOneBaseCp p).ι (y σ) =
      (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * (σ • lam) - lam) →
    ∀ (n : ℕ) (ze : ℂ_[p]), ze ^ (p ^ n) = 1 →
      ∃ D : senModuleData (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3),
        isStandardCosetSenData p hp3 ze n H
          (fun σ => (Matrix.of fun _ _ => onePlusXPadicPow p 1 (y σ) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p 2)))
          (Matrix.of fun _ _ => C ((w : ℂ_[p]) * lam) * logOneAddX₂ p 1 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p 2)) D ∧
        ∃ (C1 C1' : Matrix (Fin D.R) (Fin D.R) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).PS)
          (N : leafBundle (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupData p hp3) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.multFormalGroupFunctions p hp3)),
          leafBundleRealizesSenData D C1 C1' N

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
