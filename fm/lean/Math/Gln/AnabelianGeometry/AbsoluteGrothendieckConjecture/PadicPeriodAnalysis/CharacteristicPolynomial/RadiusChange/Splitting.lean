import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.IntermediatePolyradius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def radiusChangeSameOperator : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r r' : ℝ), 0 < r' → r' ≤ r → r < 1 →
    (∃ a : C', ‖a‖ = r) → (∃ a : C', ‖a‖ = r') →
    ∀ (n m : ℕ) [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r') i)]
      (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C'),
    (∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) →
    ∀ (X : gaussPointOperatorData (C' := C') (fun _ : Fin g => r) n m)
      (Y : gaussPointOperatorData (C' := C') (fun _ : Fin g => r') n m),
    (∀ f, (X.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ f, (Y.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ i j, (Y.e i j : MvPowerSeries (Fin g) C') = X.e i j) →
    (∀ j i, (Y.U (Y.col j) i : MvPowerSeries (Fin g) C') = X.U (X.col j) i) →
    X.ε0 = Y.ε0 → 0 < X.ε0 → X.ε0 < 1 → (∃ c0 : C', ‖c0‖ = X.ε0) → ‖κ‖ / r' ≤ X.ε0 →
    ∀ b A, X.IsStable b A → ∀ b' A', Y.IsStable b' A' → ∀ (k : ℕ) (q : MvPowerSeries (Fin g) C')
      (hq : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (hq' : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r')),
      polyradiusGaussNorm (fun _ : Fin g => r) q ≤ 1 →
      ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨q, hq⟩ -
        (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ X.ε0 →
      ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r')) (tateGaussField C' g (fun _ : Fin g => r')) ⟨q, hq'⟩ -
        (A'.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r'))‖ ≤ Y.ε0

def charpolyCongrSmallerRadius : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) (r r' : ℝ), 0 < r' → r' ≤ r →
    ∀ (n m : ℕ) [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r') i)]
      (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C')
      (X : gaussPointOperatorData (C' := C') (fun _ : Fin g => r) n m)
      (X' Y : gaussPointOperatorData (C' := C') (fun _ : Fin g => r') n m),
    (∀ f, (X'.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ f, (Y.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ i j, (Y.e i j : MvPowerSeries (Fin g) C') = X.e i j) →
    (∀ j i, (Y.U (Y.col j) i : MvPowerSeries (Fin g) C') = X.U (X.col j) i) →
    X'.ε0 = Y.ε0 →
    X.e.map Subtype.val * X'.e.map Subtype.val = X'.e.map Subtype.val →
    X'.e.map Subtype.val * X.e.map Subtype.val = X.e.map Subtype.val →
    ∀ Ups : (Fin n → MvPowerSeries (Fin g) C') →+ (Fin n → MvPowerSeries (Fin g) C'),
    (∀ w, (fun i => (X.U w i : MvPowerSeries (Fin g) C')) =
      Ups ((X.e.map Subtype.val).mulVec fun i => (w i : MvPowerSeries (Fin g) C'))) →
    (∀ w, (fun i => (X'.U w i : MvPowerSeries (Fin g) C')) =
      Ups ((X'.e.map Subtype.val).mulVec fun i => (w i : MvPowerSeries (Fin g) C'))) →
    ∀ b A, X'.IsStable b A → ∀ b' A', Y.IsStable b' A' → ∀ k : ℕ,
      ‖(A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r')) -
        (A'.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r'))‖ ≤ X'.ε0

theorem stableBasisPairRadiusChange_of (hmid : intermediatePolyradiusData) (hmix : radiusChangeSameOperator) (hend : charpolyCongrSmallerRadius) : stableBasisPairRadiusChange := by
  intro C' _ _ _ _ _ g r r' hr' hrr hr1 har har' n m _ _ d κ hdb X X' hXD hX'D hε hε0 hε1 hc0 hκ
    he1 he2 Ups hU hU'
  have hdr := hdb r (by simp)
  have hκX : ‖κ‖ / r' ≤ X.ε0 := by rw [hε]; exact hκ
  obtain ⟨Y, hYε, hYe, hYD, hYU⟩ := hmid C' g r r' hr' hrr n m d κ hdr X hXD hκX (fun _ => r')
    (fun _ => ⟨le_rfl, hrr⟩)
  obtain ⟨b, A, hst, -⟩ := X.exists_stable
  obtain ⟨b', A', hst', -⟩ := X'.exists_stable
  obtain ⟨bY, AY, hstY, -⟩ := Y.exists_stable
  have hκr : ‖κ‖ / r ≤ X.ε0 := (div_le_div_of_nonneg_left (norm_nonneg κ) hr' hrr).trans hκX
  have hrestr := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (fun _ => r') (fun _ => hr') (fun _ => hrr)).1
  refine ⟨b, A, hst, b', A', hst', fun k => ?_⟩
  obtain ⟨q, hq, hq1, hqc⟩ := charpolyApproxAtRadius_thm C' g r (hr'.trans_le hrr) hr1 har n m d κ hdr X hXD hε0 hε1 hc0
    hκr b A hst k
  have hq' : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r') := hrestr hq
  refine ⟨q, hq, hq', hqc, ?_⟩
  have h1 := hmix C' g r r' hr' hrr hr1 har har' n m d κ hdr X Y hXD hYD hYe hYU hYε.symm hε0 hε1 hc0
    hκX b A hst bY AY hstY k q hq hq' hq1 hqc
  have h2 := hend C' g r r' hr' hrr n m d κ X X' Y hX'D hYD hYe hYU (by rw [← hε, hYε]) he1 he2 Ups hU hU'
    b' A' hst' bY AY hstY k
  calc _ = ‖(algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r')) (tateGaussField C' g (fun _ : Fin g => r')) ⟨q, hq'⟩ -
          (AY.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r'))) +
        ((AY.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r')) -
          (A'.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r')))‖ := by congr 1; abel
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ X'.ε0 := by
        refine max_le (h1.trans (by rw [hYε, hε])) ?_
        rw [norm_sub_rev]; exact h2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
