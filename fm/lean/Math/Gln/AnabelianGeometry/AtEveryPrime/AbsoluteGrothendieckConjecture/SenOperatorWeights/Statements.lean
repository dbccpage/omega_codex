import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsHodgeTateLatticeWithSenMatrixAtEveryPrime {h : ℕ} (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) : Prop :=
  2 ≤ p ∧ (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
  (∀ a, Continuous fun σ : act.G => act σ a) ∧
  (∃ (c : Fin h → Fin h → ℂ_[p]) (w : Fin h → ℤ), LinearIndependent ℂ_[p] c ∧ ∀ k, WtF p act (w k) (c k)) ∧
  ∀ (w : ℤ) (c : Fin h → ℂ_[p]), WtF p act w c → N.mulVec c = (w : ℂ_[p]) • c

def SenAtEveryPrime {h R : ℕ} (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) : Prop :=
  IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N ∧ IsContinuousMatrixCocycle p act U ∧ (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
  (∃ (n1 : ℕ) (c' : ℝ), ∀ k, n1 ≤ k → ∀ i j,
    polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) (T i j) ≤ (p : ℝ) ^ ((k : ℝ) + c')) ∧
  (∀ σ ∈ act.G, cocycleOverPadicComplex p U σ * T.map (semilinearSeriesAction₂ p act σ) = (cocycleOverPadicComplex p U σ).map (LogarithmicVectorField p N) + T * cocycleOverPadicComplex p U σ) ∧
  ∀ k : ℕ, Pin p act N (torsionPointRadius p k) U T

def SenMatrixExists₂AtEveryPrime : Prop := ∀ (h R : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N → IsContinuousMatrixCocycle p act U → ∃ T, SenAtEveryPrime p act N U T

def Fun_Cut_atEveryPrime : Prop := ∀ (h R h' R' : ℕ) (act : OpenInertiaAction p h) (act' : OpenInertiaAction p h') (N : Matrix (Fin h) (Fin h) ℂ_[p])
    (N' : Matrix (Fin h') (Fin h') ℂ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h')) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))
    (T' : Matrix (Fin R') (Fin R') (padicComplexPowerSeries p h')), SenAtEveryPrime p act N U T → SenAtEveryPrime p act' N' U' T' →
    ∀ (σ : padicInertiaSubgroup p) (π : Fin h → Fin h' → ℤ_[p]) (J : Matrix (Fin R') (Fin R) (padicIntMvPowerSeries p h'))
      (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ τ ∈ H, (∀ i, ∑ j, openActionMatrixEntry p act τ i j • π j = acZ p act' (σ * τ * σ⁻¹) (π i)) ∧
      J.map (zA p) * ((U τ).map (zA p)).map (psh p (σ : padicAbsGaloisGroup p) π) =
        (U' (σ * τ * σ⁻¹) * J.map (openActionSubst p act' (σ * τ * σ⁻¹))).map (zA p)) →
    (∀ f, psh p (σ : padicAbsGaloisGroup p) π (LogarithmicVectorField p N f) = LogarithmicVectorField p N' (psh p (σ : padicAbsGaloisGroup p) π f)) ∧
    J.map (zA p) * T.map (psh p (σ : padicAbsGaloisGroup p) π) = (J.map (zA p)).map (LogarithmicVectorField p N') + T' * J.map (zA p)

def Sec_Cut_atEveryPrime : Prop := ∀ (h : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p))
    (y : padicInertiaSubgroup p → Fin h → ℤ_[p]), IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N → Coc p act H y → ∃ a : Fin h → ℂ_[p], Prim p act y a ∧
    ∀ (R : ℕ) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)),
      SenAtEveryPrime p act N U T →
      (∀ m : Fin R → padicIntMvPowerSeries p h,
        (∀ σ ∈ H, auxiliaryActionDatum p act U σ m = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (y σ)) • m) →
        SenOperatorOnVectors p N T (fun r => zA p (m r)) = (1 + lg p a) • fun r => zA p (m r)) ∧
      ∀ (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))
        (δ : Fin R → Fin h → ℤ_[p]), SenAtEveryPrime p act N U' T' → δ ≠ 0 →
        (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
        (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
        ∀ v : Fin R → padicComplexPowerSeries p h, ∑ r, v r * zA p (th p (δ r) - 1) = 0 →
          T'.mulVec v = T.mulVec v + lg p a • v

end

end AbsoluteGrothendieck.OpenSubgroupModule
