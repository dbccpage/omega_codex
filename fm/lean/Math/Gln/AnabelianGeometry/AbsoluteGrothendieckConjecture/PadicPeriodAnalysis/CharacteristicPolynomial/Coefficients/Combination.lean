import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

theorem norm_sub_le_of_indep {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {ρ : Fin g → ℝ} [Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)
    {b₁ b₂ : Fin m → (Fin n → tateGaussField C' g ρ)}
    {A₁ A₂ : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (h₁ : X.IsStable b₁ A₁) (h₂ : X.IsStable b₂ A₂) (k : ℕ) :
    ‖(A₁.charpoly.coeff k : tateGaussField C' g ρ) - (A₂.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ X.ε0 := by
  have hind := X.indep ⟨X.ε0, X.ε0_nn⟩ le_rfl h₁ h₂
  have hk := congrArg (fun P => P.coeff k) hind
  simp only [Polynomial.coeff_map] at hk
  have hmem := Ideal.Quotient.eq.1 hk
  change ‖((A₁.charpoly.coeff k - A₂.charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) : tateGaussField C' g ρ)‖ ≤ X.ε0
  exact hmem

theorem charpolyApproxCompatibleRadii_of (hc : charpolyApproxAtRadius) (hd : charpolyRestrictSmallerRadius) : charpolyApproxCompatibleRadii := by
  intro C' _ _ _ _ _ g r r' hr' hrr hr1 har har' n m _ _ d κ hdb X X' hXD hX'D hε hε0 hε1 hκ hc0 he1 he2
    Ups hU hU'
  obtain ⟨b0, A0, hst0, -⟩ := X.exists_stable
  have hdr := hdb r (by simp)
  have hκr : ‖κ‖ / r ≤ X.ε0 := by
    rw [hε]
    exact (div_le_div_of_nonneg_left (norm_nonneg κ) hr' hrr).trans hκ
  have hc0' : ∃ c0 : C', ‖c0‖ = X.ε0 := hc0
  choose q hq hq1 hqc using fun k =>
    hc C' g r (hr'.trans_le hrr) hr1 har n m d κ hdr X hXD hε0 hε1 hc0' hκr b0 A0 hst0 k
  refine ⟨q, fun k => ⟨hq k, hq1 k⟩, ?_, ?_⟩
  · intro b A hst k h
    have h2 := norm_sub_le_of_indep X hst0 hst k
    calc _ = ‖(algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
            ⟨q k, hq k⟩ - (A0.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))) +
          ((A0.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r)) -
            (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r)))‖ := by
          congr 1; abel
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ X.ε0 := max_le (hqc k) h2
  · intro b' A' hst' k h
    exact hd C' g r r' hr' hrr hr1 har har' n m d κ hdb X X' hXD hX'D hε hε0 hε1 hc0' hκ he1 he2
      Ups hU hU' b0 A0 hst0 b' A' hst' k (q k) (hq k) h (hq1 k) (hqc k)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
