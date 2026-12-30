import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.Arch

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev cyclotomicCharValue (σ : baseGaloisGroup p) : ℤ_[p] := ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])

def cyclotomicLevelClosure (l : ℕ) : Set ℂ_[p] :=
  {x | ∀ σ : baseGaloisGroup p, ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) → σ • x = x}

def cyclotomicTowerClosure : Set ℂ_[p] := {x | isFixedBySubgroup p (cyclotomicCharKer p) x}

section CharP

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def tiltUniformizer (TD : CyclotomicTiltData p Cb) (m : ℕ) : Cb := TD.eps m - 1

def tiltFixedField : Set Cb := {x | isFixedBySubgroup p (cyclotomicCharKer p) x}

def tiltLaurentField (TD : CyclotomicTiltData p Cb) (m : ℕ) : Set Cb :=
  {x | ∃ (i0 : ℤ) (c : ℕ → Cb), (∀ i, c i = 0 ∨ c i ∈ primeToPRootsOfUnity p) ∧
    HasSum (fun i => c i * tiltUniformizer p TD m ^ i) (tiltUniformizer p TD m ^ (-i0) * x)}

def tiltLaurentFieldClosed (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    IsClosed (tiltLaurentField p TD m) ∧ (1 : Cb) ∈ tiltLaurentField p TD m ∧
    (∀ x ∈ tiltLaurentField p TD m, ∀ y ∈ tiltLaurentField p TD m,
      x + y ∈ tiltLaurentField p TD m ∧ x * y ∈ tiltLaurentField p TD m ∧ -x ∈ tiltLaurentField p TD m ∧
        x⁻¹ ∈ tiltLaurentField p TD m) ∧
    tiltLaurentField p TD m ⊆ tiltFixedField p ∧ tiltLaurentField p TD m ⊆ tiltLaurentField p TD (m + 1) ∧
    (∀ (σ : baseGaloisGroup p), ∀ x ∈ tiltLaurentField p TD m, σ • x ∈ tiltLaurentField p TD m) ∧
    ∀ x ∈ tiltLaurentField p TD m, x ≠ 0 → ∃ i : ℤ, ‖x‖ = ‖tiltUniformizer p TD m‖ ^ i

def tiltTateSenProjection (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (m : ℕ) (γ : baseGaloisGroup p), 1 ≤ m → ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) →
    ∃ R : Cb →+ Cb,
      (∀ x ∈ tiltFixedField p, R x ∈ tiltLaurentField p TD m) ∧ (∀ x ∈ tiltLaurentField p TD m, R x = x) ∧
      (∀ x ∈ tiltFixedField p, R (γ • x) = γ • R x) ∧
      (∀ x ∈ tiltFixedField p,
        ‖R x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (1 - (m : ℝ)) / ((p : ℝ) - 1)) * ‖x‖) ∧
      ∀ x ∈ tiltFixedField p, ∃ V ∈ tiltFixedField p, x - R x = V - γ • V ∧
        ‖V‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (1 - (m : ℝ)) / ((p : ℝ) - 1)) *
          ((p : ℝ) ^ ((p : ℝ) ^ (1 - (m : ℝ)) / ((p : ℝ) - 1)) * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) *
            ‖x‖

def isCosetRepresentatives (H : Subgroup (baseGaloisGroup p)) (Q : Finset (baseGaloisGroup p)) : Prop :=
  (∀ q ∈ Q, q ∈ cyclotomicCharKer p) ∧ ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H

def tiltIntegralFixedFamily (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ H : Subgroup (baseGaloisGroup p), IsOpen (H : Set (baseGaloisGroup p)) →
    (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H) →
    ∃ (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
      isCosetRepresentatives p H Q ∧ Q.card = d ∧ (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (e' i)) ∧
      0 ≤ ep ∧ ep < 1 / 8 ∧
      (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖

def cocycleSmallOnSubgroup (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub →
    ∃ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) ∧ H1 ≤ H ∧ H1.Normal ∧
      ∀ σ ∈ H1, matrixSupNorm (Ub σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ))

def tiltCocycleDescent (TD : CyclotomicTiltData p Cb) : Prop :=
  tateSenTraceTilt p TD →
  ∀ (I : Type) [Nonempty I] (H1 : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb),
    IsOpen (H1 : Set (baseGaloisGroup p)) → H1.Normal → isIntegralContinuousCocycle p H1 Ub →
    (∀ σ ∈ H1, matrixSupNorm (Ub σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ))) →
    ∃ B B' : I → I → Cb, isNullColMatrix B ∧ isNullColMatrix B' ∧ tsumMatrixMul B B' = infiniteIdentityMatrix ∧
      tsumMatrixMul B' B = infiniteIdentityMatrix ∧ matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)) ∧
      ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (Ub τ) (fun i j => τ • B i j) = B

def charPDescentConclusion (H : Subgroup (baseGaloisGroup p)) {I : Type} (Ub : baseGaloisGroup p → I → I → Cb) : Prop :=
  ∃ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb),
    IsOpen (H' : Set (baseGaloisGroup p)) ∧ H' ≤ H ∧ γ ∈ H' ∧ 1 ≤ m ∧
    ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) ∧
    (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) ∧
    isNullColMatrix B ∧ isNullColMatrix B' ∧ tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
    matrixSupNorm (B - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (B' - infiniteIdentityMatrix) < 1 ∧
    (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) ∧
    (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
      (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) ∧
    ∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H'

def tiltDecompletionBasis (TD : CyclotomicTiltData p Cb) : Prop :=
  unitDescentWeakBound → tiltLaurentFieldClosed p TD → tiltTateSenProjection p TD → tiltIntegralFixedFamily p TD →
  ∀ (I : Type) [Nonempty I] (H1 : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (B B' : I → I → Cb),
    IsOpen (H1 : Set (baseGaloisGroup p)) → H1.Normal → isIntegralContinuousCocycle p H1 Ub →
    (∀ σ ∈ H1, matrixSupNorm (Ub σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ))) →
    isNullColMatrix B → isNullColMatrix B' → tsumMatrixMul B B' = infiniteIdentityMatrix → tsumMatrixMul B' B = infiniteIdentityMatrix →
    matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)) →
    (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (Ub τ) (fun i j => τ • B i j) = B) →
    charPDescentConclusion p H1 Ub

def tiltDecompletionTrivial (TD : CyclotomicTiltData p Cb) : Prop :=
  unitDescentWeakBound → tiltLaurentFieldClosed p TD → tiltTateSenProjection p TD → tiltIntegralFixedFamily p TD →
  ∀ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m : ℕ),
    IsOpen (H' : Set (baseGaloisGroup p)) → (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') →
    γ ∈ H' → 1 ≤ m → ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) →
    (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) →
    ∃ (c' d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
      isCosetRepresentatives p H' Q ∧ Q.card = d ∧
      (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) ∧ 0 ≤ ep ∧ ep < 1 / 8 ∧
      (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ ∧
      ∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))

end CharP

def charPDescentOfSteps : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb),
    tiltLaurentFieldClosed p TD ∧ tiltTateSenProjection p TD ∧ tiltIntegralFixedFamily p TD ∧ tateSenTraceTilt p TD ∧
    cocycleSmallOnSubgroup p TD ∧ tiltCocycleDescent p TD ∧ tiltDecompletionBasis p TD ∧ tiltDecompletionTrivial p TD) →
  unitDescentWeakBound → CharPNormalCosetFamily

def padicIntReduction (K : Type) [Field K] [CharP K p] : ℤ_[p] →+* K :=
  (ZMod.castHom (dvd_refl p) K).comp PadicInt.toZMod

def substitutionMatrix₂ {K : Type} [Field K] {R : ℕ} (v sv : K)
    (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) (P : MvPowerSeries (Fin 1) K) :
    Fin R × ℕ → Fin R × ℕ → K :=
  fun a b => v ^ a.2 * MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) a.2)
    (A a.1 b.1 * MvPowerSeries.C (sv ^ b.2)⁻¹ * P ^ b.2)

def tiltCocycle {Cb : Type} [Field Cb] [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb) :
    baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → Cb :=
  fun σ => substitutionMatrix₂ vb (σ • vb) ((U σ).map (MvPowerSeries.map (padicIntReduction p Cb)))
    (padicBinomialSeries₂ (padicIntReduction p Cb) (cyclotomicCharValue p σ) - 1)

section Bridge

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def sharpRadiusElement (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) : ℂ_[p] :=
  TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm vb)

def untiltCocycle (TD : CyclotomicTiltData p Cb) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb) (n : ℕ) :
    baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → ℂ_[p] :=
  fun σ => substitutionMatrix₂ (sharpRadiusElement p TD vb n) (σ • sharpRadiusElement p TD vb n)
    ((U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)) (padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p σ) - 1)

end Bridge

def seqToPowerSeries {R : ℕ} (c : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) : Fin R → (rankOneBaseCp p).PS :=
  fun i => (fun m : Fin 1 →₀ ℕ => v (i, m 0) * (c ^ m 0)⁻¹ : MvPowerSeries (Fin 1) ℂ_[p])

def columnSeriesMatrix {R : ℕ} (c : ℂ_[p]) (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]) :
    Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
  fun i j => seqToPowerSeries p c (fun a => Th a (j, 0)) i

def tiltUntiltCocyclesContinuous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (vb : Cb), 0 < R → isSenGaloisData p R H0 U → 0 < ‖vb‖ → ‖vb‖ < 1 →
    isIntegralContinuousCocycle p H0 (tiltCocycle p U vb) ∧ (∀ n, isIntegralContinuousCocycle p H0 (untiltCocycle p TD U vb n)) ∧
    ∀ n, ∀ σ ∈ H0, ∀ i j, ‖untiltCocycle p TD U vb n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (tiltCocycle p U vb σ i j))‖ ≤ (p : ℝ)⁻¹

def sharpRadiusNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (n : ℕ),
    ‖sharpRadiusElement p TD (TD.eps 0 - 1) n‖ =
        (p : ℝ) ^ (-(1 / ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1)))) ∧
      AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ≤ ‖sharpRadiusElement p TD (TD.eps 0 - 1) n‖ ∧
      ‖sharpRadiusElement p TD (TD.eps 0 - 1) n‖ ∈ admissibleNormRadii ℂ_[p] p ∧
      ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∃ vb : Cb, 0 < ‖vb‖ ∧ ‖vb‖ < 1 ∧ ‖sharpRadiusElement p TD vb n‖ = r

def seqToPowerSeriesIsometry : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : ℕ) (c : ℂ_[p]), 0 < ‖c‖ → ‖c‖ < 1 →
    (∀ v : Fin R × ℕ → ℂ_[p], tendstoZeroCofinite p v →
      (∀ i, seqToPowerSeries p c v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (seqToPowerSeries p c v) = vectorSupNorm p v) ∧
    ∀ f : Fin R → (rankOneBaseCp p).PS, (∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖) →
      ∃ v, tendstoZeroCofinite p v ∧ seqToPowerSeries p c v = f

def seqToPowerSeriesEquivariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (R : ℕ) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb) (n : ℕ),
    0 < ‖vb‖ → ‖vb‖ < 1 → ∀ (σ : baseGaloisGroup p) (v : Fin R × ℕ → ℂ_[p]), tendstoZeroCofinite p v →
      senSemilinearAction p hp3 U σ (seqToPowerSeries p (sharpRadiusElement p TD vb n) v) =
        seqToPowerSeries p (sharpRadiusElement p TD vb n) (semilinearMatrixAction p (untiltCocycle p TD U vb n) σ v)

def seqToPowerSeriesDeriv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (vb : Cb) (n : ℕ), 0 < ‖vb‖ → ‖vb‖ < 1 →
    ∀ v w : Fin R × ℕ → ℂ_[p], tendstoZeroCofinite p v → tendstoZeroCofinite p w →
      (hasSenDerivative₂ p hp3 ‖sharpRadiusElement p TD vb n‖ H U (seqToPowerSeries p (sharpRadiusElement p TD vb n) v)
          (seqToPowerSeries p (sharpRadiusElement p TD vb n) w) ↔
        hasSenDerivAt p H (untiltCocycle p TD U vb n) v w)

def senOperatorSeriesForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (vb : Cb) (n : ℕ) (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]),
    0 < R → isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    0 < ‖vb‖ → ‖vb‖ < 1 → isNullColMatrix Th → isSenDerivMatrix p H (untiltCocycle p TD U vb n) Th →
    (∀ i j, columnSeriesMatrix p (sharpRadiusElement p TD vb n) Th i j ∈
      tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖sharpRadiusElement p TD vb n‖) ∧
    (∀ i j, polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => ‖sharpRadiusElement p TD vb n‖)
      (columnSeriesMatrix p (sharpRadiusElement p TD vb n) Th i j) ≤ matrixSupNorm Th) ∧
    (∀ v : Fin R × ℕ → ℂ_[p], tendstoZeroCofinite p v →
      seqToPowerSeries p (sharpRadiusElement p TD vb n) (infiniteMatrixMulVec p Th v) = fun i =>
        (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (seqToPowerSeries p (sharpRadiusElement p TD vb n) v i) +
          ((columnSeriesMatrix p (sharpRadiusElement p TD vb n) Th).mulVec (seqToPowerSeries p (sharpRadiusElement p TD vb n) v)) i) ∧
    isSenOperatorAtRadius₂ p hp3 ‖sharpRadiusElement p TD vb n‖ H U (columnSeriesMatrix p (sharpRadiusElement p TD vb n) Th)

def pinnedOperatorUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T T' : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS)
    (r r' : ℝ), isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    r ∈ admissibleNormRadii ℂ_[p] p → r' ∈ admissibleNormRadii ℂ_[p] p → r ≤ r' →
    (∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    (∀ i j, T' i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r') →
    isSenOperatorAtRadius₂ p hp3 r H U T → isSenOperatorAtRadius₂ p hp3 r' H U T' → T = T'

def pinnedOperatorCommutes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS)
    (r : ℝ), isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    r ∈ admissibleNormRadii ℂ_[p] p → (∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    isSenOperatorAtRadius₂ p hp3 r H U T → ∀ σ ∈ H,
      senCocycleMatrixCp p U σ * T.map ((multFormalGroupFunctions p hp3).act σ) =
        (senCocycleMatrixCp p U σ).map (fun f => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) + T * senCocycleMatrixCp p U σ

def gaussNormMono : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r r' : ℝ) (f : (rankOneBaseCp p).PS), 0 < r → r ≤ r' →
    f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r' →
    f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r ∧
      polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r') f

def jetNormBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ), (multFormalGroupData p hp3).n0 ≤ n →
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n),
      (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).jt n f) ≤
        polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) f

def senOperatorOfBound : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb), TiltCongruentCocyclesDerivatives p TD) →
  ExistsSenOperatorOfTilt

def cyclotomicTateSenProjection : Prop :=
  ∀ (l : ℕ) (γ : baseGaloisGroup p), 1 ≤ l → ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    ∃ R : ℂ_[p] →+ ℂ_[p],
      (∀ x ∈ cyclotomicTowerClosure p, R x ∈ cyclotomicLevelClosure p l) ∧ (∀ x ∈ cyclotomicLevelClosure p l, R x = x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, R (γ • x) = γ • R x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, ‖R x‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * ‖x‖) ∧
      ∀ x ∈ cyclotomicTowerClosure p, ∃ V ∈ cyclotomicTowerClosure p, x - R x = V - γ • V ∧
        ‖V‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) *
          ((p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) *
            ‖x‖

def untiltBasisConclusion {I : Type} (H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g : baseGaloisGroup p) (Bt Bt'' : I → I → ℂ_[p]) {d : ℕ} (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ) : Prop :=
  isNullColMatrix Bt ∧ isNullColMatrix Bt'' ∧ tsumMatrixMul Bt Bt'' = infiniteIdentityMatrix ∧ tsumMatrixMul Bt'' Bt = infiniteIdentityMatrix ∧
  matrixSupNorm (Bt - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (Bt'' - infiniteIdentityMatrix) < 1 ∧
  (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ ‖cyclotomicCharValue p g - 1‖ →
    matrixSupNorm (tsumMatrixMul Bt'' (tsumMatrixMul (V σ) (fun i j => σ • Bt i j)) - infiniteIdentityMatrix) ≤ (p : ℝ)⁻¹) ∧
  Tendsto (fun τ => matrixSupNorm (tsumMatrixMul Bt'' (tsumMatrixMul (V τ) (fun i j => τ • Bt i j)) - infiniteIdentityMatrix))
    (𝓝[((H' ⊓ cyclotomicCharKer p : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p))] 1) (𝓝 0) ∧
  isCosetRepresentatives p H' Q ∧ Q.card = d ∧
  (∀ i, ‖b i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i) ∧ ‖g • b i - b i‖ ≤ (p : ℝ)⁻¹) ∧
  0 ≤ ep ∧ ep < 1 / 8 ∧
  (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖

section Transfer

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def untiltTransfer (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (Un : ℕ → baseGaloisGroup p → I → I → ℂ_[p]),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub → (∀ n, isIntegralContinuousCocycle p H (Un n)) →
    (∀ n, ∀ σ ∈ H, ∀ i j, ‖Un n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (Ub σ i j))‖ ≤ (p : ℝ)⁻¹) →
    ∀ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb)
      (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
    IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H → γ ∈ H' → 1 ≤ m →
    ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) →
    (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) →
    isNullColMatrix B → isNullColMatrix B' → tsumMatrixMul B B' = infiniteIdentityMatrix → tsumMatrixMul B' B = infiniteIdentityMatrix →
    matrixSupNorm (B - infiniteIdentityMatrix) < 1 → matrixSupNorm (B' - infiniteIdentityMatrix) < 1 →
    (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) →
    (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
      (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) →
    (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') →
    isCosetRepresentatives p H' Q → Q.card = d →
    (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) → 0 ≤ ep → ep < 1 / 8 →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ →
    (∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) →
    ∀ n : ℕ, ∃ Bt'' : I → I → ℂ_[p],
      untiltBasisConclusion p H' (Un n) (γ ^ (p ^ (n + 2 + c')))
        (fun i j => TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (B i j))) Bt'' Q
        (fun i => TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (e' i))) ep

end Transfer

def senDescentOverCp : Prop :=
  tateSenTraceCp p → unitDescentWeakBound → cyclotomicTateSenProjection p →
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g : baseGaloisGroup p) (l : ℕ) (Bt Bt'' : I → I → ℂ_[p]) (d : ℕ) (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') → g ∈ H' → 3 ≤ l →
    ‖cyclotomicCharValue p g - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    untiltBasisConclusion p H' V g Bt Bt'' Q b ep →
    ∃ Th : I → I → ℂ_[p], isNullColMatrix Th ∧ matrixSupNorm Th ≤ (p : ℝ) ^ ((l : ℝ) + 1) ∧
      isSenDerivMatrix p H V Th

def senBoundOfDescent : Prop :=
  CharPNormalCosetFamily → (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p) → unitDescentWeakBound →
  (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → cyclotomicTateSenProjection p) →
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb), TiltCongruentCocyclesDerivatives p TD

def finiteSenRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (k : ℕ) (H : Subgroup (baseGaloisGroup p))
    (M : baseGaloisGroup p → Matrix (Fin k) (Fin k) ℂ_[p]) (Th : Matrix (Fin k) (Fin k) ℂ_[p])
    (E : List ℕ), IsOpen (H : Set (baseGaloisGroup p)) → 0 < k →
    isIntegralContinuousCocycle p H (fun σ i j => M σ i j) → (∀ σ ∈ H, ∀ τ ∈ H, ∀ i j, σ • M τ i j = M τ i j) →
    isSenDerivMatrix p H (fun σ i j => M σ i j) (fun i j => Th i j) →
    (∀ σ ∈ H, (E.map fun e => M σ - (cyclotomicCharCp p σ) ^ e • (1 : Matrix (Fin k) (Fin k) ℂ_[p])).prod = 0) →
    (E.map fun e => Th - (e : ℂ_[p]) • (1 : Matrix (Fin k) (Fin k) ℂ_[p])).prod = 0

def senOperatorTorsionFibres : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS),
    isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, isSenOperatorAtRadius₂ p hp3 r H U T) →
    ∀ (m : ℕ) (ζ : ℂ_[p]), ζ ^ (p ^ m) = 1 → ∃ Hz : Subgroup (padicInertiaSubgroup p),
      IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ H ∧ (∀ σ ∈ Hz, isOneModPow p m (inertiaCyclotomicCharVal p σ)) ∧
      isSenDerivMatrix p Hz (fun σ i j => senCocycleFibre p U ζ σ i j)
        (fun i j => T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1)) i j) ∧
      isSenDerivMatrix p Hz (fun σ i j => senCocycleJetMatrix p U ζ σ i j)
        (fun i j => Matrix.fromBlocks (T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1))) 0
          (T.map (fun f => AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f)))
          (T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1)) + 1) i j)

def senOperatorTorsionRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS),
    isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, isSenOperatorAtRadius₂ p hp3 r H U T) →
    ∀ (n m : ℕ) (ζ : ℂ_[p]), ζ ^ (p ^ m) = 1 → ‖ζ - 1‖ ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n →
      T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1)) * T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1)) =
          T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1)) ∧
      (1 - T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1))) *
          T.map (fun f => AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f)) *
        T.map (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.seriesEvalCp (ζ - 1)) = 0

def senRelationsOfFibres : Prop := senOperatorTorsionFibres → finiteSenRelations → senOperatorTorsionRelations

def jetConditionOfRelations : Prop :=
  senOperatorTorsionRelations → AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.formalNormalFormExists → AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.firstTwoTaylorCoeffs → JetConditionOfTilt

end

end AbsoluteGrothendieck.SenDataFromTilt.Arch
