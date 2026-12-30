import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def sharpRoot (TD : CyclotomicTiltData p Cb) (N : ℕ) (x : Cb) : ℂ_[p] :=
  TD.sharp ((iterateFrobeniusEquiv Cb p N).symm x)

def normSharpRootEq (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (N : ℕ) (x : Cb), ‖sharpRoot p TD N x‖ = ‖x‖ ^ (((p : ℝ) ^ N)⁻¹)

def SharpCongruenceModPowP (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (j : ℕ) (x y : Cb), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ j)) →
    ‖TD.sharp x - TD.sharp y‖ ≤ (p : ℝ) ^ (-((j : ℝ) + 1))

def sharpRootTsumModP (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (N : ℕ) {ι : Type} (a : ι → Cb), (∀ k, ‖a k‖ ≤ 1) → Tendsto a cofinite (𝓝 0) →
    ‖sharpRoot p TD N (∑' k, a k) - ∑' k, sharpRoot p TD N (a k)‖ ≤ (p : ℝ)⁻¹

def sharpRootMatrixMulModP (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (N : ℕ) {I : Type} (A B : I → I → Cb), isNullColMatrix A → isNullColMatrix B →
    (∀ i j, ‖A i j‖ ≤ 1) → (∀ i j, ‖B i j‖ ≤ 1) → ∀ i j,
      ‖sharpRoot p TD N (tsumMatrixMul A B i j) -
        tsumMatrixMul (fun i j => sharpRoot p TD N (A i j)) (fun i j => sharpRoot p TD N (B i j)) i j‖
        ≤ (p : ℝ)⁻¹

end Tilt

def fixedBasisBoundedCoords : Prop :=
  ∀ (H' : Subgroup (baseGaloisGroup p)) (Q : Finset (baseGaloisGroup p)) (d : ℕ) (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H' : Set (baseGaloisGroup p)) →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') →
    isCosetRepresentatives p H' Q → Q.card = d →
    (∀ i, ‖b i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i)) → 0 ≤ ep →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖ →
    (∀ y : ℂ_[p], isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y → ∃ c : Fin d → ℂ_[p],
      (∀ i, c i ∈ cyclotomicTowerClosure p ∧ ‖c i‖ ≤ (p : ℝ) ^ ep * ‖y‖) ∧ y = ∑ i, c i * b i) ∧
    ∀ c : Fin d → ℂ_[p], (∀ i, c i ∈ cyclotomicTowerClosure p) → ∑ i, c i * b i = 0 → c = 0

section Frame

variable {I J : Type}

def czeroCombination (g : J → I → ℂ_[p]) (c : J → ℂ_[p]) : I → ℂ_[p] := fun i => ∑' j, c j * g j i

def isLevelFrame (H'' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p]) (l : ℕ) (ep : ℝ)
    (g : J → I → ℂ_[p]) (E : baseGaloisGroup p → J → J → ℂ_[p]) (Θ : J → J → ℂ_[p])
    (F F' : I → I → ℂ_[p]) (Cm : J → I → ℂ_[p]) : Prop :=
  IsOpen (H'' : Set (baseGaloisGroup p)) ∧ 0 ≤ ep ∧
  (∀ σ ∈ H'', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))) ∧
  (∀ j, tendstoZeroCofinite p (g j) ∧ ∀ i, ‖g j i‖ ≤ 1) ∧
  (∀ σ ∈ H'', inertiaCyclotomicChar p σ = 1 → ∀ j, semilinearMatrixAction p V σ (g j) = g j) ∧
  (∀ v, tendstoZeroCofinite p v → (∀ σ ∈ H'', inertiaCyclotomicChar p σ = 1 → semilinearMatrixAction p V σ v = v) →
    ∃ c : J → ℂ_[p], tendstoZeroCofinite p c ∧ (∀ j, c j ∈ cyclotomicTowerClosure p) ∧
      (∀ j, ‖c j‖ ≤ (p : ℝ) ^ ep * vectorSupNorm p v) ∧ v = czeroCombination p g c) ∧
  (∀ c : J → ℂ_[p], tendstoZeroCofinite p c → (∀ j, c j ∈ cyclotomicTowerClosure p) → czeroCombination p g c = 0 → c = 0) ∧
  (∀ σ ∈ H'', isNullColMatrix (E σ) ∧ (∀ j j', E σ j j' ∈ cyclotomicLevelClosure p l) ∧
    ∀ j, semilinearMatrixAction p V σ (g j) = czeroCombination p g (fun j' => E σ j' j)) ∧
  isNullColMatrix Θ ∧ (∀ j j', Θ j j' ∈ cyclotomicLevelClosure p l) ∧
  Tendsto (fun σ => matrixSupNorm (fun j j' =>
      (cyclotomicCharCp p σ - 1)⁻¹ * (E σ j j' - infiniteIdentityMatrix j j') - Θ j j'))
    (𝓝[{σ | σ ∈ H'' ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 0) ∧
  isNullColMatrix F ∧ isNullColMatrix F' ∧ tsumMatrixMul F F' = infiniteIdentityMatrix ∧ tsumMatrixMul F' F = infiniteIdentityMatrix ∧
  (∀ i j, ‖F i j‖ ≤ 1) ∧ (∀ i j, ‖F' i j‖ ≤ 1) ∧
  ∀ i', tendstoZeroCofinite p (fun j => Cm j i') ∧ (∀ j, Cm j i' ∈ cyclotomicTowerClosure p ∧ ‖Cm j i'‖ ≤ (p : ℝ) ^ ep) ∧
    (fun i => F i i') = czeroCombination p g (fun j => Cm j i')

def frameSenMatrix (g : J → I → ℂ_[p]) (Θ : J → J → ℂ_[p]) (Cm : J → I → ℂ_[p])
    (F' : I → I → ℂ_[p]) : I → I → ℂ_[p] :=
  fun i i' => ∑' j, g j i * ∑' j', Θ j j' * ∑' k, Cm j' k * F' k i'

end Frame

def existsLevelFrame : Prop :=
  tateSenTraceCp p → unitDescentWeakBound → cyclotomicTateSenProjection p →
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g0 : baseGaloisGroup p) (l : ℕ) (Bt Bt'' : I → I → ℂ_[p]) (d : ℕ) (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') → g0 ∈ H' → 3 ≤ l →
    ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    untiltBasisConclusion p H' V g0 Bt Bt'' Q b ep →
    ∃ (H'' : Subgroup (baseGaloisGroup p)) (l'' : ℕ) (ep'' : ℝ) (J : Type) (g : J → I → ℂ_[p])
      (E : baseGaloisGroup p → J → J → ℂ_[p]) (Θ : J → J → ℂ_[p]) (F F' : I → I → ℂ_[p])
      (Cm : J → I → ℂ_[p]),
      H'' ≤ H' ∧ l'' ≤ l + 3 ∧ ep'' ≤ 1 ∧ isLevelFrame p H'' V l'' ep'' g E Θ F F' Cm ∧
      matrixSupNorm Θ ≤ (p : ℝ) ^ ((l : ℝ) + 1)

def derivativeFromFrame : Prop :=
  cyclotomicTateSenProjection p →
  ∀ (I J : Type) [Nonempty I] (H'' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (l : ℕ) (ep : ℝ) (g : J → I → ℂ_[p]) (E : baseGaloisGroup p → J → J → ℂ_[p]) (Θ : J → J → ℂ_[p])
    (F F' : I → I → ℂ_[p]) (Cm : J → I → ℂ_[p]),
    1 ≤ l → isIntegralContinuousCocycle p H'' V → isLevelFrame p H'' V l ep g E Θ F F' Cm →
    (∀ v w, tendstoZeroCofinite p v → tendstoZeroCofinite p w →
      (∀ σ ∈ H'', inertiaCyclotomicChar p σ = 1 → semilinearMatrixAction p V σ v = v) →
      Tendsto (fun σ => vectorSupNorm p (fun i =>
          (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i) - w i))
        (𝓝[{σ | σ ∈ H'' ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 0) →
      w = infiniteMatrixMulVec p (frameSenMatrix p g Θ Cm F') v) ∧
    (∀ j, hasSenDerivAt p H'' V (g j) (czeroCombination p g (fun j' => Θ j' j))) ∧
    isNullColMatrix (frameSenMatrix p g Θ Cm F') ∧
    matrixSupNorm (frameSenMatrix p g Θ Cm F') ≤ (p : ℝ) ^ ep * matrixSupNorm Θ

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
