import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.TwoRadiiStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def charpolyApproxAtRadius : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r : ℝ), 0 < r → r < 1 → (∃ a : C', ‖a‖ = r) →
    ∀ (n m : ℕ) [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C'),
    (∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) →
    ∀ (X : gaussPointOperatorData (C' := C') (fun _ : Fin g => r) n m),
    (∀ f, (X.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    0 < X.ε0 → X.ε0 < 1 → (∃ c0 : C', ‖c0‖ = X.ε0) → ‖κ‖ / r ≤ X.ε0 →
    ∀ b A, X.IsStable b A → ∀ k, ∃ (q : MvPowerSeries (Fin g) C')
      (hq : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)),
      polyradiusGaussNorm (fun _ : Fin g => r) q ≤ 1 ∧
      ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨q, hq⟩ -
        (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ X.ε0

def charpolyRestrictSmallerRadius : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r r' : ℝ), 0 < r' → r' ≤ r → r < 1 →
    (∃ a : C', ‖a‖ = r) → (∃ a : C', ‖a‖ = r') →
    ∀ (n m : ℕ) [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r') i)]
      (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C'),
    (∀ s ∈ ({r, r'} : Set ℝ), ∀ f ∈ tateAlgebraEqualRadius C' g s,
      d f ∈ tateAlgebraEqualRadius C' g s ∧ polyradiusGaussNorm (fun _ : Fin g => s) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => s) f / s) →
    ∀ (X : gaussPointOperatorData (C' := C') (fun _ : Fin g => r) n m)
      (X' : gaussPointOperatorData (C' := C') (fun _ : Fin g => r') n m),
    (∀ f, (X.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ f, (X'.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    X.ε0 = X'.ε0 → 0 < X.ε0 → X.ε0 < 1 → (∃ c0 : C', ‖c0‖ = X.ε0) → ‖κ‖ / r' ≤ X'.ε0 →
    X.e.map Subtype.val * X'.e.map Subtype.val = X'.e.map Subtype.val →
    X'.e.map Subtype.val * X.e.map Subtype.val = X.e.map Subtype.val →
    ∀ Ups : (Fin n → MvPowerSeries (Fin g) C') →+ (Fin n → MvPowerSeries (Fin g) C'),
    (∀ w, (fun i => (X.U w i : MvPowerSeries (Fin g) C')) =
      Ups ((X.e.map Subtype.val).mulVec fun i => (w i : MvPowerSeries (Fin g) C'))) →
    (∀ w, (fun i => (X'.U w i : MvPowerSeries (Fin g) C')) =
      Ups ((X'.e.map Subtype.val).mulVec fun i => (w i : MvPowerSeries (Fin g) C'))) →
    ∀ b A, X.IsStable b A → ∀ b' A', X'.IsStable b' A' → ∀ (k : ℕ) (q : MvPowerSeries (Fin g) C')
      (hq : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (hq' : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r')),
      polyradiusGaussNorm (fun _ : Fin g => r) q ≤ 1 →
      ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨q, hq⟩ -
        (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ X.ε0 →
      ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r')) (tateGaussField C' g (fun _ : Fin g => r')) ⟨q, hq'⟩ -
        (A'.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r'))‖ ≤ X'.ε0

def seriesSliceFirstVar {C' : Type*} [NontriviallyNormedField C'] {g : ℕ} (f : MvPowerSeries (Fin (g + 1)) C')
    (k : ℕ) : MvPowerSeries (Fin g) C' :=
  fun I => coeff (Finsupp.cons k I) f

def sliceFieldsExist : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C'] (g : ℕ)
    (ρ : Fin (g + 1) → ℝ) [Fact (∀ i, 0 < ρ i)] [Fact (∀ i : Fin g, 0 < ρ i.succ)] (c : C'),
    ‖c‖ = ρ 0 →
    ∃ (F₁ : Type) (_ : NontriviallyNormedField F₁) (_ : IsUltrametricDist F₁) (_ : CompleteSpace F₁)
      (j₁ : tateGaussField C' g (fun i => ρ i.succ) →+* F₁)
      (J : polyradiusTateAlgebra C' (g + 1) ρ →+* tateAlgebraEqualRadius F₁ 1 1)
      (F' : Type) (_ : NormedField F') (_ : IsUltrametricDist F') (_ : CompleteSpace F')
      (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F') (κ : tateGaussField C' (g + 1) ρ →+* F'),
      (∀ x, ‖j₁ x‖ = ‖x‖) ∧ DenseRange j₁ ∧
      (∀ (f : polyradiusTateAlgebra C' (g + 1) ρ) (k : ℕ) (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈
          polyradiusTateAlgebra C' g (fun i => ρ i.succ)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
              (tateConst (fun i => ρ i.succ) c))) ^ k) ∧
      (∀ f : polyradiusTateAlgebra C' (g + 1) ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
        polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C')) ∧
      (∀ f : tateAlgebraEqualRadius F₁ 1 1, ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) ∧
      (∀ (y : F') (ε : ℝ), 0 < ε → ∃ a b : tateAlgebraEqualRadius F₁ 1 1,
        (∃ pa : MvPolynomial (Fin 1) F₁, (a : MvPowerSeries (Fin 1) F₁) = pa) ∧
        (∃ pb : MvPolynomial (Fin 1) F₁, (b : MvPowerSeries (Fin 1) F₁) = pb) ∧
        b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε) ∧
      (∀ x, ‖κ x‖ = ‖x‖) ∧ (∀ f, κ (algebraMap _ _ f) = ι (J f))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
