import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.MonomialProductFormula
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.MixedValue
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.PolynomialSplitting
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.FarPointData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.FrameAsm
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

theorem mahlerCoeff_mul_left {I : Type} [Fintype I] {A : Type} [CommRing A] (z : I → A) (f : (I →₀ ℕ) → A) (c : A)
    (m : I →₀ ℕ) : Vec.mahlerCoefficient z (fun k => c * f k) m = c * Vec.mahlerCoefficient z f m := by
  show Vec.pair (c • f) _ = c * Vec.pair f _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem entry_homog {N : ℕ} {S R : Type} [CommRing R] (g : S → R) (B A : Matrix (Fin N) (Fin N) S) (i j : Fin N) :
    ((((B.map fun z => (MvPolynomial.C (g z) : MvPolynomial (Fin N × Fin N) R)) * Matrix.mvPolynomialX (Fin N) (Fin N) R *
      (A.map fun z => (MvPolynomial.C (g z) : MvPolynomial (Fin N × Fin N) R))) i j)).IsHomogeneous 1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_
  have h1 : (∑ k, (MvPolynomial.C (g (B i k)) : MvPolynomial (Fin N × Fin N) R) * MvPolynomial.X (k, l)).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin N × Fin N) (g (B i k))).mul (MvPolynomial.isHomogeneous_X R (k, l))
  simpa using h1.mul (MvPolynomial.isHomogeneous_C (Fin N × Fin N) (g (A l j)))

theorem monomialPolynomial_isHomogeneous {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] (a b : GL (Fin N) K)
    (m : Emb p K → Fin N → Fin N → ℕ) (σ : Emb p K) :
    (Frame.monQ a b m σ).IsHomogeneous (∑ i, ∑ j, m σ i j) := by
  dsimp only [Frame.monQ]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => ?_
  have h := (entry_homog (R := ℂ_[p]) (fun z => embIn ℂ_[p] σ z) (b⁻¹ : GL (Fin N) K).1 (a⁻¹ : GL (Fin N) K).1 i j).pow (m σ i j)
  rw [one_mul] at h
  exact h

end ArtinAllFieldsProofs.AnalyticPairing.FrameAsm
