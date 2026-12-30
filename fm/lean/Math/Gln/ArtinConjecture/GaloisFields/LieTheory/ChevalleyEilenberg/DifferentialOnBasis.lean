import Gln.ArtinConjecture.GaloisFields.LieTheory.ChevalleyEilenberg.RelativeMinorExpansion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.RationalEquivariance
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix
namespace ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem isArchimedeanExtension_triv : IsArchimedeanExtension D j (1 : Representation ℂ (GL (Fin D.N) D.K) ℂ) (triv D ℂ) := by
  refine ⟨fun γ => rfl, fun v ℓ => ⟨MvPolynomial.C (ℓ v), 0, fun k => ?_⟩⟩
  simp

theorem realPart_realToLie (Y : RealLieAlgebraCoordinates D j) : Y1 D j (rl D j Y) = Y := by
  funext ι a b
  simp only [Y1]
  rw [realToLie_of_mem_cmType D j Y ι.1 ι.2, rl_cj_eq_neg_conjTranspose D j Y ι.1 ι.2]
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, sub_neg_eq_add, Matrix.add_apply,
    Matrix.of_apply]
  ring

theorem imagPart_realToLie (Y : RealLieAlgebraCoordinates D j) : Y2 D j (rl D j Y) = 0 := by
  funext ι a b
  simp only [Y2]
  rw [realToLie_of_mem_cmType D j Y ι.1 ι.2, rl_cj_eq_neg_conjTranspose D j Y ι.1 ι.2]
  simp

theorem dC_rl_eq_dR (F : RamanujanSelberg.G D.K D.N → ℂ) (Y : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) : dC D j F (rl D j Y) x = rightDerivative₃ D j F Y x := by
  unfold dC
  rw [realPart_realToLie, imagPart_realToLie]
  have : rightDerivative₃ D j F 0 x = 0 := by unfold rightDerivative₃; exact map_zero _
  rw [this, mul_zero, add_zero]

theorem dRho_triv_eq_zero (Z : ComplexLieAlgebraCoordinates D) (w : ℂ) (ℓ : Module.Dual ℂ ℂ) : dRho D (triv D ℂ) Z w ℓ = 0 := by
  simp [dRho]

theorem cons_zero_vanish {n : ℕ} {U : Subgroup (FiniteAdelicGL₁₁ D)} {β : Alt D ℂ (n + 1)}
    (hβ : β ∈ Om D j (triv D ℂ) U (n + 1)) (Z : ComplexLieAlgebraCoordinates D) (hZ : ∀ ι, Z (cj D ι) = Z ι) (R : Fin n → ComplexLieAlgebraCoordinates D) :
    β (Fin.cons Z R) = 0 :=
  hβ.1 _ ⟨0, fun ι => by simpa using hZ ι⟩

section ord
variable [LinearOrder (xPT D j)]

theorem bracket_basis_conj_eq (p q : xIx D j) (ι : D.K →+* ℂ) :
    complexLieBracket D (xE D j p) (xE D j q) (cj D ι) = complexLieBracket D (xE D j p) (xE D j q) ι := by
  simp only [complexLieBracket, basisVector_conj, neg_mul_neg]

theorem bracketTerm_basis_eq_zero {n : ℕ} {U : Subgroup (FiniteAdelicGL₁₁ D)} {β : Alt D ℂ n} (hβ : β ∈ Om D j (triv D ℂ) U n)
    (Q : Finset (xIx D j)) (hQ : Q.card = n + 1) (x : RamanujanSelberg.G D.K D.N) :
    chevalleyEilenbergPairTerm D n β (fun m => xE D j (Q.orderEmbOfFin hQ m)) x = 0 := by
  rcases n with _ | k'
  · rfl
  · simp only [chevalleyEilenbergPairTerm]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs
    · rw [cons_zero_vanish D j hβ _ (bracket_basis_conj_eq D j _ _)]
      simp
    · rfl

theorem chevalleyEilenberg_basis_eq_sum {n : ℕ} {U : Subgroup (FiniteAdelicGL₁₁ D)} {β : Alt D ℂ n} (hβ : β ∈ Om D j (triv D ℂ) U n)
    (Q : Finset (xIx D j)) (hQ : Q.card = n + 1) (ℓ : Module.Dual ℂ ℂ) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j (triv D ℂ) n β (fun m => xE D j (Q.orderEmbOfFin hQ m)) ℓ x =
      ∑ m : Fin (n + 1), (-1 : ℂ) ^ (m : ℕ) *
        rightDerivative₃ D j (fun y => ℓ (β (fun i => xE D j (Q.orderEmbOfFin hQ (m.succAbove i))) y))
          (chartBasisCoord D j (Q.orderEmbOfFin hQ m)) x := by
  unfold diagonalChevalleyEilenbergValue
  rw [bracketTerm_basis_eq_zero D j hβ Q hQ x, map_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dRho_triv_eq_zero, add_zero]
  congr 1
  exact dC_rl_eq_dR D j _ _ x

end ord
end ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion
