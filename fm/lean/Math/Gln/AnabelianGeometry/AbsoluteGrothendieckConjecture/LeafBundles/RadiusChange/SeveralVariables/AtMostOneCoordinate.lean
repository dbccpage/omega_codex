import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.EqualPolyradius

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

def radiusChangeAtMostOneCoord : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r r' : ℝ), 0 < r' → r' ≤ r → r < 1 →
    (∃ a : C', ‖a‖ = r) → (∃ a : C', ‖a‖ = r') →
    ∀ (n m : ℕ) (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C'),
    (∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) →
    ∀ (ρ ρ' : Fin g → ℝ) [Fact (∀ j, 0 < ρ j)] [Fact (∀ j, 0 < ρ' j)],
    (∀ j, ρ j = r ∨ ρ j = r') → (∀ j, ρ' j = r ∨ ρ' j = r') → (∀ j, ρ' j ≤ ρ j) →
    (∀ j l, ρ' j ≠ ρ j → ρ' l ≠ ρ l → j = l) →
    ∀ (Z : gaussPointOperatorData (C' := C') ρ n m) (Z' : gaussPointOperatorData (C' := C') ρ' n m),
    (∀ f, (Z.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ f, (Z'.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ l j, (Z'.e l j : MvPowerSeries (Fin g) C') = Z.e l j) →
    (∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin g) C') = Z.U (Z.col j) l) →
    (∀ l j, (Z.e l j : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r) →
    (∀ j l, (Z.U (Z.col j) l : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r) →
    Z.ε0 = Z'.ε0 → 0 < Z.ε0 → Z.ε0 < 1 → (∃ c0 : C', ‖c0‖ = Z.ε0) → ‖κ‖ / r' ≤ Z.ε0 →
    ∀ b A, Z.IsStable b A → ∀ b' A', Z'.IsStable b' A' → ∀ (k : ℕ) (q : MvPowerSeries (Fin g) C')
      (hq : q ∈ polyradiusTateAlgebra C' g ρ) (hq' : q ∈ polyradiusTateAlgebra C' g ρ'),
      polyradiusGaussNorm ρ q ≤ 1 →
      ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) ⟨q, hq⟩ - (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ Z.ε0 →
      ‖algebraMap (polyradiusTateAlgebra C' g ρ') (tateGaussField C' g ρ') ⟨q, hq'⟩ - (A'.charpoly.coeff k : tateGaussField C' g ρ')‖ ≤
        Z'.ε0

theorem radius_change_atMostOne_of_coordinate (hstep : radiusChangeCoordinate) : radiusChangeAtMostOneCoord := by
  intro C' _ _ _ _ _ g r r' hr' hrr hr1 har har' n m d κ hdb ρ ρ' _ _ hρ hρ' hle hone Z Z' hZD hZ'D he hU
    heR hUR hε hε0 hε1 hc0 hκ b A hst b' A' hst' k q hq hq' hq1 hqc
  by_cases hex : ∃ i, ρ' i ≠ ρ i
  · obtain ⟨i, hi⟩ := hex
    exact hstep C' g r r' hr' hrr hr1 har har' n m d κ hdb ρ ρ' i hρ hρ'
      (fun j hj => by by_contra hc; exact hj (hone j i hc hi)) (hle i) Z Z' hZD hZ'D he hU heR hUR hε hε0
      hε1 hc0 hκ b A hst b' A' hst' k q hq hq' hq1 hqc
  · push_neg at hex
    have hrr' : ρ' = ρ := funext hex
    subst hrr'
    exact same_q Z Z' (fun f => by rw [hZD, hZ'D]) he hU hε hst hst' k _ hqc

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
