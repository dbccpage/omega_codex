import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.ProductRule
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

section cart
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem cartanR (hE : IsArchimedeanExtension D j σ ρi) [FiniteDimensional ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ}
    (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (W : RealLieAlgebraCoordinates D j) (hW : InCompactLieAlgebra₃ D j W) (Y' : Fin n → ComplexLieAlgebraCoordinates D)
    (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    rightDerivative₃ D j (fun y => ℓ (ω Y' y)) W x + dRho D ρi (rl D j W) (ω Y' x) ℓ =
      ∑ k, ℓ (ω (Function.update Y' k (complexLieBracket D (rl D j W) (Y' k))) x) := by
  have heq : (fun t : ℝ => ℓ (ω (fun m => ad D (kap D j W t) (Y' m)) x)) =
      fun t => ℓ (ρi (kap D j W t) (ω Y' (x * ex D j (t • W)))) := by
    funext t; rw [hω.2.2.2 (kap D j W t) (inUnitaryCompactSubgroup_kap D j W hW t) _ (kap_inf D j W t) Y' x]
  have h1 := hasDerivAt_form_adjoint_kap D j ω x ℓ W Y'
  rw [heq] at h1
  let d : Module.Dual ℂ V →ₗ[ℂ] ℂ :=
    { toFun := fun ℓ' => rightDerivative₃ D j (fun y => ℓ' (ω Y' y)) W x
      map_add' := fun a b => realDeriv_fun_add D j (hω.2.1 Y' a) (hω.2.1 Y' b) W x
      map_smul' := fun c a => realDeriv_const_mul D j (hω.2.1 Y' a) c W x }
  have hw : ∀ ℓ' : Module.Dual ℂ V, HasDerivAt (fun t : ℝ => ℓ' (ω Y' (x * ex D j (t • W)))) (d ℓ') 0 := by
    intro ℓ'
    have hG := ((hω.2.1 Y' ℓ' x).differentiable (by simp) 0).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => t • W) W 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const W
    exact hG.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := hasDerivAt_dual_rep_kap_apply D j hE W (fun t => ω Y' (x * ex D j (t • W))) d hw ℓ
  have h3 := h1.unique h2
  simp only [zero_smul, ex_zero, mul_one] at h3
  exact h3.symm

theorem bracket_add_smul_left (R S X : ComplexLieAlgebraCoordinates D) (c : ℂ) : complexLieBracket D (R + c • S) X = complexLieBracket D R X + c • complexLieBracket D S X := by
  funext ι
  simp only [complexLieBracket, Pi.add_apply, Pi.smul_apply, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel

theorem cartanC (hE : IsArchimedeanExtension D j σ ρi) [FiniteDimensional ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ}
    (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (A : ComplexLieAlgebraCoordinates D) (hA : ∀ ι, A (cj D ι) = A ι) (Y' : Fin n → ComplexLieAlgebraCoordinates D)
    (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    dC D j (fun y => ℓ (ω Y' y)) A x + dRho D ρi A (ω Y' x) ℓ =
      ∑ k, ℓ (ω (Function.update Y' k (complexLieBracket D A (Y' k))) x) := by
  have hR := cartanR D j hE ω hω (Y1 D j A) (inCompactLieAlgebra_Y1 D j A hA) Y' x ℓ
  have hS := cartanR D j hE ω hω (Y2 D j A) (inCompactLieAlgebra_Y2 D j A hA) Y' x ℓ
  have hd := decomp D j A
  have e1 : dRho D ρi A (ω Y' x) ℓ = dRho D ρi (rl D j (Y1 D j A)) (ω Y' x) ℓ +
      Complex.I * dRho D ρi (rl D j (Y2 D j A)) (ω Y' x) ℓ := by
    conv_lhs => rw [hd]
    rw [dRho_add_Z D j hE, dRho_smul_Z D j hE]
  have e2 : ∀ k, ℓ (ω (Function.update Y' k (complexLieBracket D A (Y' k))) x) =
      ℓ (ω (Function.update Y' k (complexLieBracket D (rl D j (Y1 D j A)) (Y' k))) x) +
      Complex.I * ℓ (ω (Function.update Y' k (complexLieBracket D (rl D j (Y2 D j A)) (Y' k))) x) := by
    intro k
    conv_lhs => rw [hd]
    rw [bracket_add_smul_left, AlternatingMap.map_update_add, AlternatingMap.map_update_smul]
    simp
  rw [e1, Finset.sum_congr rfl (fun k _ => e2 k), Finset.sum_add_distrib, ← Finset.mul_sum, ← hR, ← hS]
  unfold dC
  ring

end cart

end ArtinGaloisProofs.drd
