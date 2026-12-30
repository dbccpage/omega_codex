import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.CompletedGaussField

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def latticeOverSliceTate : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r : ℝ), 0 < r → r < 1 → ∀ (c : C'), ‖c‖ = r →
    ∀ (n m : ℕ) [Fact (∀ i : Fin (g + 1), 0 < (fun _ : Fin (g + 1) => r) i)]
      [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      (X : gaussPointOperatorData (C' := C') (fun _ : Fin (g + 1) => r) n m),
    0 < X.ε0 → X.ε0 < 1 →
    ∀ (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
      (j₁ : tateGaussField C' g (fun _ : Fin g => r) →+* F₁)
      (J : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) →+* tateAlgebraEqualRadius F₁ 1 1)
      (F' : Type) [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F']
      (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F') (κ : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r) →+* F'),
      (∀ x, ‖j₁ x‖ = ‖x‖) → DenseRange j₁ →
      (∀ (f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (k : ℕ)
        (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
              (tateConst (fun _ : Fin g => r) c))) ^ k) →
      (∀ f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
        polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
          polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C')) →
      (∀ f : tateAlgebraEqualRadius F₁ 1 1, ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) →
      (∀ (y : F') (ε : ℝ), 0 < ε → ∃ a b : tateAlgebraEqualRadius F₁ 1 1,
        (∃ pa : MvPolynomial (Fin 1) F₁, (a : MvPowerSeries (Fin 1) F₁) = pa) ∧
        (∃ pb : MvPolynomial (Fin 1) F₁, (b : MvPowerSeries (Fin 1) F₁) = pb) ∧
        b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε) →
      (∀ x, ‖κ x‖ = ‖x‖) → (∀ f, κ (algebraMap _ _ f) = ι (J f)) →
    ∀ b A, X.IsStable b A → ∀ k, ∃ β : tateAlgebraEqualRadius F₁ 1 1,
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (β : MvPowerSeries (Fin 1) F₁) ≤ 1 ∧
      ‖κ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) - ι β‖ ≤ X.ε0

def sliceTateApproximation : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    (g : ℕ) (r : ℝ), 0 < r → r < 1 → ∀ (c : C'), ‖c‖ = r →
    ∀ [Fact (∀ i : Fin (g + 1), 0 < (fun _ : Fin (g + 1) => r) i)]
      [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
    (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
      (j₁ : tateGaussField C' g (fun _ : Fin g => r) →+* F₁)
      (J : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) →+* tateAlgebraEqualRadius F₁ 1 1)
      (F' : Type) [NormedField F'] [IsUltrametricDist F']
      (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F'),
      (∀ x, ‖j₁ x‖ = ‖x‖) → DenseRange j₁ →
      (∀ (f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (k : ℕ)
        (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
              (tateConst (fun _ : Fin g => r) c))) ^ k) →
      (∀ f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
        polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
          polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C')) →
      (∀ f : tateAlgebraEqualRadius F₁ 1 1, ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) →
    ∀ (β : tateAlgebraEqualRadius F₁ 1 1), polyradiusGaussNorm (fun _ => (1 : ℝ)) (β : MvPowerSeries (Fin 1) F₁) ≤ 1 →
    ∀ (ε0 : ℝ), 0 < ε0 →
    ∃ (f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r))
      (t : MvPowerSeries (Fin g) C') (ht : seriesAddFirstVar t ∈ polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)),
      polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C') ≤ 1 ∧
      polyradiusGaussNorm (fun _ : Fin g => r) t = 1 ∧
      ‖ι (J ⟨seriesAddFirstVar t, ht⟩)‖ ≤ 1 ∧
      ‖ι β * ι (J ⟨seriesAddFirstVar t, ht⟩) - ι (J f)‖ ≤ ε0

theorem charpolyLatticeReduction_of_sliceTateApproximation (hL : latticeOverSliceTate) (hA : sliceTateApproximation) : charpolyLatticeReductionModSmall := by
  intro C' _ _ _ _ _ g r hr0 hr1 ⟨c, hc⟩ n m _ X hε0 hε1 _ b A hst k
  have : Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i) := ⟨fun _ => hr0⟩
  have : Fact (∀ i : Fin g, 0 < (fun _ : Fin (g + 1) => r) i.succ) := ⟨fun _ => hr0⟩
  obtain ⟨F₁, _, _, _, j₁, J, F', _, _, _, ι, κ, hj, hd, hsl, hJ, hι, hden, hκ, hκJ⟩ :=
    sliceFieldsExist_thm C' g (fun _ : Fin (g + 1) => r) c hc
  obtain ⟨β, hβ1, hβ⟩ := hL C' g r hr0 hr1 c hc n m X hε0 hε1 F₁ j₁ J F' ι κ hj hd hsl hJ hι hden hκ hκJ
    b A hst k
  obtain ⟨f, t, ht, hf1, ht1, hJt, hap⟩ := hA C' g r hr0 hr1 c hc F₁ j₁ J F' ι hj hd hsl hJ hι β hβ1
    X.ε0 hε0
  refine ⟨f, t, ht, hf1, ht1, ?_⟩
  rw [← hκ, map_sub, map_mul, hκJ, hκJ]
  set y := κ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))
  have e : y * ι (J ⟨seriesAddFirstVar t, ht⟩) - ι (J f) =
      (y - ι β) * ι (J ⟨seriesAddFirstVar t, ht⟩) + (ι β * ι (J ⟨seriesAddFirstVar t, ht⟩) - ι (J f)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hap)
  rw [norm_mul]
  calc ‖y - ι β‖ * ‖ι (J ⟨seriesAddFirstVar t, ht⟩)‖ ≤ X.ε0 * 1 :=
        mul_le_mul hβ hJt (norm_nonneg _) hε0.le
    _ = X.ε0 := mul_one _

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
