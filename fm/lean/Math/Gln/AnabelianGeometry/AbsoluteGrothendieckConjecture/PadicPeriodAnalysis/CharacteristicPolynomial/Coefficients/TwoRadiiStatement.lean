import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.CayleyHamilton

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def charpolyApproxCompatibleRadii : Prop :=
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
    X.ε0 = X'.ε0 → 0 < X.ε0 → X.ε0 < 1 → ‖κ‖ / r' ≤ X'.ε0 → (∃ c0 : C', ‖c0‖ = X.ε0) →
    X.e.map Subtype.val * X'.e.map Subtype.val = X'.e.map Subtype.val →
    X'.e.map Subtype.val * X.e.map Subtype.val = X.e.map Subtype.val →
    ∀ Ups : (Fin n → MvPowerSeries (Fin g) C') →+ (Fin n → MvPowerSeries (Fin g) C'),
    (∀ w, (fun i => (X.U w i : MvPowerSeries (Fin g) C')) =
      Ups ((X.e.map Subtype.val).mulVec fun i => (w i : MvPowerSeries (Fin g) C'))) →
    (∀ w, (fun i => (X'.U w i : MvPowerSeries (Fin g) C')) =
      Ups ((X'.e.map Subtype.val).mulVec fun i => (w i : MvPowerSeries (Fin g) C'))) →
    ∃ q : ℕ → MvPowerSeries (Fin g) C',
      (∀ k, q k ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (q k) ≤ 1) ∧
      (∀ b A, X.IsStable b A → ∀ k (h : q k ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)),
        ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨q k, h⟩ -
          (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ X.ε0) ∧
      (∀ b A, X'.IsStable b A → ∀ k (h : q k ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r')),
        ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r')) (tateGaussField C' g (fun _ : Fin g => r')) ⟨q k, h⟩ -
          (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r'))‖ ≤ X'.ε0)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
