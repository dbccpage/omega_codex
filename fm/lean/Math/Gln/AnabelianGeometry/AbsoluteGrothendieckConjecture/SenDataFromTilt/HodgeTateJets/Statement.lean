import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm MvPowerSeries Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def diffQuotientLimitZero : Prop :=
  ∀ (Hc : Subgroup (padicInertiaSubgroup p)) (c d : ℂ_[p]), IsOpen (Hc : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ Hc, inertiaCyclotomicCharVal p σ = 1 → σ • c = c) →
    Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • c - c) - d‖)
      (𝓝[{σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) → d = 0

def evalVecAt {R : ℕ} (x : ℂ_[p]) (v : Fin R → (rankOneBaseCp p).PS) : Fin R → ℂ_[p] :=
  fun i => seriesEvalCp x (v i)

def firstJetAt {R : ℕ} (x : ℂ_[p]) (v : Fin R → (rankOneBaseCp p).PS) : Fin R ⊕ Fin R → ℂ_[p] :=
  Sum.elim (fun i => seriesEvalCp x (v i)) (fun i => seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (v i)))

def IdempotentOfEigenvaluesZeroOne : Prop :=
  ∀ (K : Type) [Field K] (R : ℕ) (e g : Matrix (Fin R) (Fin R) K) (k : Fin R → ℕ),
    IsUnit g → (∀ i, k i ≤ 1) → e * g = g * Matrix.diagonal (fun i => (k i : K)) → e * e = e

def OffDiagBlockCornerVanishes : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ) (e B : Matrix (Fin R) (Fin R) K)
    (g : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) K) (k : Fin R ⊕ Fin R → ℕ),
    IsUnit g → e * e = e →
    Matrix.fromBlocks e 0 B (e + 1) * g = g * Matrix.diagonal (fun i => (k i : K)) →
    (1 - e) * B * e = 0

def equivariantQuotientSenRelation : Prop :=
  ∀ (hp3 : 3 ≤ p) (R : ℕ) (N : Type) [Fintype N] [DecidableEq N] (r C : ℝ)
    (H Hz : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (π : (Fin R → (rankOneBaseCp p).PS) → N → ℂ_[p])
    (W : padicInertiaSubgroup p → Matrix N N ℂ_[p]) (Th g : Matrix N N ℂ_[p]) (k : N → ℕ),
    diffQuotientLimitZero p → IsOpen (Hz : Set (padicInertiaSubgroup p)) →
    (∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) → π (v + v') = π v + π v') →
    (∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v) →
    (∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) → ∀ j, ‖π v j‖ ≤ C * vectorGaussNorm r v) →
    (∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      (∀ i, senSemilinearAction p hp3 U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      π (senSemilinearAction p hp3 U σ v) = W σ *ᵥ fun j => σ • π v j) →
    (∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
      π (fun i => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (v i) + (T *ᵥ v) i) = Th *ᵥ π v) →
    (∀ c, ∃ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧ π v = c) →
    IsUnit g → (∀ σ ∈ Hz, W σ * g.map (fun x => σ • x) =
      g * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k i)) →
    isSenOperatorAtRadius₂ p hp3 r H U T →
    Th * g = g * Matrix.diagonal (fun i => (k i : ℂ_[p]))

def TwoRelationsAtTorsionPoint : Prop :=
  ∀ (hp3 : 3 ≤ p) (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS),
    diffQuotientLimitZero p → isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    ∀ n : ℕ, isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) H U T →
    ∀ χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p], (∀ t ∈ (rankOneBaseCp p).T, χ t = 1) →
      T.map (seriesEvalCp (torsionRootOfUnity p χ n - 1)) * T.map (seriesEvalCp (torsionRootOfUnity p χ n - 1)) =
          T.map (seriesEvalCp (torsionRootOfUnity p χ n - 1)) ∧
      (1 - T.map (seriesEvalCp (torsionRootOfUnity p χ n - 1))) *
          T.map (fun f => seriesEvalCp (torsionRootOfUnity p χ n - 1) (pderiv (R := ℂ_[p]) 0 f)) *
        T.map (seriesEvalCp (torsionRootOfUnity p χ n - 1)) = 0

def jetConditionOfDiffQuotient : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb], CyclotomicTiltData p Cb → diffQuotientLimitZero p) → JetConditionOfTilt

end

end AbsoluteGrothendieck.SenDataFromTilt.J
