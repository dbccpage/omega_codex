import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.DerivedRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SignLemma.HeckeOperatorCochains
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeDifferential
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem heckeOperator_cochain_apply {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D)
    (hfin : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) (i : ℕ) (ω : Alt D V i) (Z : Fin i → ComplexLieAlgebraCoordinates D)
    (y : RamanujanSelberg.G D.K D.N) :
    ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains (V := V) D U t hfin i ω Z y = ∑ h ∈ hfin.toFinset, ω Z (y * adelicOfFinitePart D (Quotient.out h)) := by
  simp only [ArtinGaloisProofs.HeckeOperatorsOnCochains.heckeOperatorCochains, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.compAlternatingMap_apply, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem ex_comm (x g : RamanujanSelberg.G D.K D.N) (hg : adelicInfinitePart D g = 1) (Y : RealLieAlgebraCoordinates D j) :
    x * ex D j Y * g = x * g * ex D j Y := by
  rw [mul_assoc, mul_assoc, comm_parts D (ex_fin D j Y) hg]

theorem rightDerivative_sum_translates (F : RamanujanSelberg.G D.K D.N → ℂ)
    (hF : ∀ x', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => F (x' * ex D j Y)))
    {α : Type} (u : Finset α) (g : α → RamanujanSelberg.G D.K D.N) (hg : ∀ c, adelicInfinitePart D (g c) = 1) (Y : RealLieAlgebraCoordinates D j)
    (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (fun y => ∑ c ∈ u, F (y * g c)) Y x = ∑ c ∈ u, rightDerivative₃ D j F Y (x * g c) := by
  unfold rightDerivative₃
  have e : (fun Y' : RealLieAlgebraCoordinates D j => ∑ c ∈ u, F (x * ex D j Y' * g c)) =
      ∑ c ∈ u, (fun Y' => F (x * g c * ex D j Y')) := by
    funext Y'; rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun c _ => ?_; rw [ex_comm D j x (g c) (hg c)]
  rw [e, fderiv_sum (fun c _ => ((hF (x * g c)).differentiable (by simp)) 0), ContinuousLinearMap.sum_apply]

theorem dC_sum_mul_right (F : RamanujanSelberg.G D.K D.N → ℂ)
    (hF : ∀ x', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => F (x' * ex D j Y)))
    {α : Type} (u : Finset α) (g : α → RamanujanSelberg.G D.K D.N) (hg : ∀ c, adelicInfinitePart D (g c) = 1) (Z : ComplexLieAlgebraCoordinates D)
    (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => ∑ c ∈ u, F (y * g c)) Z x = ∑ c ∈ u, dC D j F Z (x * g c) := by
  unfold dC
  rw [rightDerivative_sum_translates D j F hF u g hg, rightDerivative_sum_translates D j F hF u g hg, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem pairTerm_sum_translates {V : Type} [AddCommGroup V] [Module ℂ V] {α : Type} (u : Finset α) (g : α → RamanujanSelberg.G D.K D.N) :
    ∀ (k : ℕ) (ω ω' : Alt D V k), (∀ Z y, ω' Z y = ∑ c ∈ u, ω Z (y * g c)) →
    ∀ X x, chevalleyEilenbergPairTerm D k ω' X x = ∑ c ∈ u, chevalleyEilenbergPairTerm D k ω X (x * g c)
  | 0, _, _, _, _, _ => by simp [chevalleyEilenbergPairTerm]
  | k' + 1, ω, ω', hω, X, x => by
    simp only [chevalleyEilenbergPairTerm, hω, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp

theorem chevalleyEilenbergValue_sum_translates {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (hext : IsArchimedeanExtension D j σ ρi) (U : Subgroup (FiniteAdelicGL₁₁ D))
    {α : Type} (u : Finset α) (g : α → RamanujanSelberg.G D.K D.N) (hg : ∀ c, adelicInfinitePart D (g c) = 1)
    (k : ℕ) (ω : Alt D V k) (hω : ω ∈ Om D j ρi U k) (ω' : Alt D V k) (hω' : ∀ Z y, ω' Z y = ∑ c ∈ u, ω Z (y * g c))
    (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi k ω' X ℓ x = ∑ c ∈ u, diagonalChevalleyEilenbergValue D j ρi k ω X ℓ (x * g c) := by
  unfold diagonalChevalleyEilenbergValue
  have h1 : ∀ i : Fin (k + 1), dC D j (fun y => ℓ (ω' (Fin.removeNth i X) y)) (X i) x =
      ∑ c ∈ u, dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) (x * g c) := by
    intro i
    have e : (fun y => ℓ (ω' (Fin.removeNth i X) y)) = fun y => ∑ c ∈ u, ℓ (ω (Fin.removeNth i X) (y * g c)) := by
      funext y; rw [hω', map_sum]
    rw [e]
    exact dC_sum_mul_right D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (hω.2.1 _ ℓ) u g hg (X i) x
  have h2 : ∀ i : Fin (k + 1), dRho D ρi (X i) (ω' (Fin.removeNth i X) x) ℓ =
      ∑ c ∈ u, dRho D ρi (X i) (ω (Fin.removeNth i X) (x * g c)) ℓ := by
    intro i; rw [hω']; exact dRho_sum D j σ ρi hext (X i) u _ ℓ
  have h3 : ℓ (chevalleyEilenbergPairTerm D k ω' X x) = ∑ c ∈ u, ℓ (chevalleyEilenbergPairTerm D k ω X (x * g c)) := by
    rw [pairTerm_sum_translates D u g k ω ω' hω' X x, map_sum]
  rw [Finset.sum_add_distrib, h3]
  congr 1
  have h4 : ∀ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * (dC D j (fun y => ℓ (ω' (Fin.removeNth i X) y)) (X i) x +
      dRho D ρi (X i) (ω' (Fin.removeNth i X) x) ℓ) = ∑ c ∈ u, (-1 : ℂ) ^ (i : ℕ) *
      (dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) (x * g c) +
      dRho D ρi (X i) (ω (Fin.removeNth i X) (x * g c)) ℓ) := by
    intro i; rw [h1 i, h2 i, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => h4 i)]
  exact Finset.sum_comm

end ArtinGaloisProofs.CochainHeckeDifferential
