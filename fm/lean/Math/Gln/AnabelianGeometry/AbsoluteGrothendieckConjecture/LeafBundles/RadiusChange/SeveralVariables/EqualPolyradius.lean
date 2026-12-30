import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.OneVariableStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Combination

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [Fact (∀ i, 0 < ρ i)] {n m : ℕ}

theorem stable_of_same (Z Z' : gaussPointOperatorData (C' := C') ρ n m)
    (hD : ∀ f, (Z'.D f : MvPowerSeries (Fin g) C') = Z.D f)
    (he : ∀ l j, (Z'.e l j : MvPowerSeries (Fin g) C') = Z.e l j)
    (hU : ∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin g) C') = Z.U (Z.col j) l)
    {b : Fin m → (Fin n → tateGaussField C' g ρ)} {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (h : Z'.IsStable b A) : Z.IsStable b A := by
  have hee : Z'.e = Z.e := Matrix.ext fun l j => Subtype.ext (he l j)
  have hK : Z'.eK = Z.eK := by simp only [gaussPointOperatorData.eK, hee]
  have hDD : Z'.D = Z.D := AddMonoidHom.ext fun f => Subtype.ext (hD f)
  have hδ : Z'.δ = Z.δ := by
    have key : ∀ (D1 D2 : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
        (h1 : ∀ a c, D1 (a * c) = D1 a * c + a * D1 c) (h2 : ∀ a c, D2 (a * c) = D2 a * c + a * D2 c),
        D1 = D2 → gaussFieldDerivation D1 h1 = gaussFieldDerivation D2 h2 := by
      rintro D1 D2 h1 h2 rfl
      rfl
    exact key _ _ _ _ hDD
  have hUc : ∀ j, Z'.U (Z'.col j) = Z.U (Z.col j) := fun j => funext fun l => Subtype.ext (hU j l)
  have hUt : ∀ v, Z'.GaussFieldExtendedOperator v = Z.GaussFieldExtendedOperator v := by
    intro v
    change Z'.eK.mulVec (fun i => Z'.δ (v i)) + ∑ j, v j • Z'.ι (Z'.U (Z'.col j)) =
      Z.eK.mulVec (fun i => Z.δ (v i)) + ∑ j, v j • Z.ι (Z.U (Z.col j))
    simp only [hK, hδ, hUc]
    rfl
  have hV : Z'.V = Z.V := by simp only [gaussPointOperatorData.V, hK]
  exact ⟨h.1, by rw [h.2.1, hV], fun j => by rw [← hUt]; exact h.2.2 j⟩

theorem radiusChange_same_coeff (Z Z' : gaussPointOperatorData (C' := C') ρ n m)
    (hD : ∀ f, (Z'.D f : MvPowerSeries (Fin g) C') = Z.D f)
    (he : ∀ l j, (Z'.e l j : MvPowerSeries (Fin g) C') = Z.e l j)
    (hU : ∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin g) C') = Z.U (Z.col j) l)
    {b b' : Fin m → (Fin n → tateGaussField C' g ρ)} {A A' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (hst : Z.IsStable b A) (hst' : Z'.IsStable b' A') (k : ℕ) :
    ‖(A.charpoly.coeff k : tateGaussField C' g ρ) - (A'.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ Z.ε0 :=
  norm_sub_le_of_indep Z hst (stable_of_same Z Z' hD he hU hst') k

theorem same_q (Z Z' : gaussPointOperatorData (C' := C') ρ n m)
    (hD : ∀ f, (Z'.D f : MvPowerSeries (Fin g) C') = Z.D f)
    (he : ∀ l j, (Z'.e l j : MvPowerSeries (Fin g) C') = Z.e l j)
    (hU : ∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin g) C') = Z.U (Z.col j) l)
    (hε : Z.ε0 = Z'.ε0)
    {b b' : Fin m → (Fin n → tateGaussField C' g ρ)} {A A' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (hst : Z.IsStable b A) (hst' : Z'.IsStable b' A') (k : ℕ) (x : tateGaussField C' g ρ)
    (hx : ‖x - (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ Z.ε0) :
    ‖x - (A'.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ Z'.ε0 := by
  have h2 := radiusChange_same_coeff Z Z' hD he hU hst hst' k
  calc ‖x - (A'.charpoly.coeff k : tateGaussField C' g ρ)‖
      = ‖(x - (A.charpoly.coeff k : tateGaussField C' g ρ)) +
          ((A.charpoly.coeff k : tateGaussField C' g ρ) - (A'.charpoly.coeff k : tateGaussField C' g ρ))‖ := by
        congr 1; abel
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ Z'.ε0 := by rw [← hε]; exact max_le hx h2

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
