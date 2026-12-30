import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.CompactLieAlgebra
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix Matrix.Norms.Operator
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem continuous_multilinearMap_lieAlgebra {n : ℕ} (f : MultilinearMap ℂ (fun _ : Fin n => ComplexLieAlgebraCoordinates D) ℂ) : Continuous f := by
  let b := Module.finBasis ℂ (ComplexLieAlgebraCoordinates D)
  have key : ∀ X : Fin n → ComplexLieAlgebraCoordinates D, f X = ∑ r : Fin n → Fin (Module.finrank ℂ (ComplexLieAlgebraCoordinates D)),
      (∏ i, b.coord (r i) (X i)) • f (fun i => b (r i)) := by
    intro X
    conv_lhs => rw [show X = fun i => ∑ k, b.coord k (X i) • b k from funext fun i => (b.sum_repr (X i)).symm]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ]
  have hc : ∀ k, Continuous (b.coord k) := fun k => (b.coord k).continuous_of_finiteDimensional
  rw [show (f : (Fin n → ComplexLieAlgebraCoordinates D) → ℂ) = fun X => ∑ r : Fin n → Fin (Module.finrank ℂ (ComplexLieAlgebraCoordinates D)),
      (∏ i, b.coord (r i) (X i)) • f (fun i => b (r i)) from funext key]
  fun_prop

def mlC {n : ℕ} (f : MultilinearMap ℂ (fun _ : Fin n => ComplexLieAlgebraCoordinates D) ℂ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => ComplexLieAlgebraCoordinates D) ℂ :=
  { toMultilinearMap := f.restrictScalars ℝ, cont := continuous_multilinearMap_lieAlgebra D f }

theorem hasDerivAt_multilinearMap_comp_curve {n : ℕ} (f : MultilinearMap ℂ (fun _ : Fin n => ComplexLieAlgebraCoordinates D) ℂ) (c : ℝ → Fin n → ComplexLieAlgebraCoordinates D)
    (c' : Fin n → ComplexLieAlgebraCoordinates D) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun t => f (c t)) (∑ k, f (Function.update (c 0) k (c' k))) 0 := by
  have h := ((mlC D f).hasFDerivAt (c 0)).comp_hasDerivAt (0 : ℝ) hc
  convert h using 1
  · rfl
  · exact ((mlC D f).linearDeriv_apply (c 0) c').symm

theorem kap_val (W : RealLieAlgebraCoordinates D j) (t : ℝ) (ι : D.K →+* ℂ) :
    ((kap D j W t ι : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (t • rl D j W ι) := by
  rw [kap, coe_eU_eq_exp₂, Complex.coe_smul]

theorem kap_inv_val (W : RealLieAlgebraCoordinates D j) (t : ℝ) (ι : D.K →+* ℂ) :
    (((kap D j W t ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (t • (-rl D j W ι)) := by
  rw [Matrix.coe_units_inv, kap_val, smul_neg, Matrix.exp_neg]

theorem ad_curve (W : RealLieAlgebraCoordinates D j) (X : ComplexLieAlgebraCoordinates D) :
    HasDerivAt (fun t : ℝ => ad D (kap D j W t) X) (complexLieBracket D (rl D j W) X) 0 := by
  apply hasDerivAt_pi.mpr
  intro ι
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (rl D j W ι) (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-rl D j W ι) (0 : ℝ)
  have h3 := (h1.mul_const (X ι)).mul h2
  have e : (fun t : ℝ => ad D (kap D j W t) X ι) =
      fun t => NormedSpace.exp (t • rl D j W ι) * X ι * NormedSpace.exp (t • (-rl D j W ι)) := by
    funext t; simp only [ad, kap_val, kap_inv_val]
  rw [e]
  convert h3 using 1
  · rfl
  · have z : ∀ M : Matrix (Fin D.N) (Fin D.N) ℂ, NormedSpace.exp ((0 : ℝ) • M) = 1 := fun M => by
      rw [zero_smul, NormedSpace.exp_zero]
    erw [z, z]
    simp only [complexLieBracket, one_mul, mul_one, mul_neg]
    abel

theorem ad_one (X : ComplexLieAlgebraCoordinates D) : ad D 1 X = X := by
  funext ι; simp [ad]

def dualEvalMultilinear {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (ω : Alt D V n) (x : RamanujanSelberg.G D.K D.N)
    (ℓ : Module.Dual ℂ V) : MultilinearMap ℂ (fun _ : Fin n => ComplexLieAlgebraCoordinates D) ℂ :=
  (ℓ.comp (LinearMap.proj x)).compMultilinearMap ω.toMultilinearMap

theorem dualEvalMultilinear_apply {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (ω : Alt D V n) (x : RamanujanSelberg.G D.K D.N)
    (ℓ : Module.Dual ℂ V) (X : Fin n → ComplexLieAlgebraCoordinates D) : dualEvalMultilinear D ω x ℓ X = ℓ (ω X x) := rfl

theorem hasDerivAt_form_adjoint_kap {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (ω : Alt D V n) (x : RamanujanSelberg.G D.K D.N)
    (ℓ : Module.Dual ℂ V) (W : RealLieAlgebraCoordinates D j) (Y' : Fin n → ComplexLieAlgebraCoordinates D) :
    HasDerivAt (fun t : ℝ => ℓ (ω (fun m => ad D (kap D j W t) (Y' m)) x))
      (∑ k, ℓ (ω (Function.update Y' k (complexLieBracket D (rl D j W) (Y' k))) x)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => fun m => ad D (kap D j W t) (Y' m)) (fun m => complexLieBracket D (rl D j W) (Y' m)) 0 :=
    hasDerivAt_pi.mpr fun m => ad_curve D j W (Y' m)
  have := hasDerivAt_multilinearMap_comp_curve D (dualEvalMultilinear D ω x ℓ) _ _ hc
  simp only [kap_zero, ad_one, dualEvalMultilinear_apply] at this
  exact this

section cart
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem dRho_sum (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) {ι' : Type} (s : Finset ι') (c : ι' → ℂ) (v : ι' → V)
    (ℓ : Module.Dual ℂ V) : dRho D ρi Z (∑ i ∈ s, c i • v i) ℓ = ∑ i ∈ s, c i * dRho D ρi Z (v i) ℓ := by
  induction s using Finset.induction_on with
  | empty => simp [dRho_zero_v D j hE]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dRho_add_v D j hE, dRho_smul_v D j hE, ih]

theorem hasDerivAt_dual_rep_kap_apply (hE : IsArchimedeanExtension D j σ ρi) [FiniteDimensional ℂ V] (W : RealLieAlgebraCoordinates D j) (w : ℝ → V)
    (d : Module.Dual ℂ V →ₗ[ℂ] ℂ) (hw : ∀ ℓ' : Module.Dual ℂ V, HasDerivAt (fun t => ℓ' (w t)) (d ℓ') 0)
    (ℓ : Module.Dual ℂ V) :
    HasDerivAt (fun t : ℝ => ℓ (ρi (kap D j W t) (w t))) (d ℓ + dRho D ρi (rl D j W) (w 0) ℓ) 0 := by
  let b := Module.finBasis ℂ V
  have e : (fun t : ℝ => ℓ (ρi (kap D j W t) (w t))) =
      fun t => ∑ i, b.coord i (w t) * ℓ (ρi (kap D j W t) (b i)) := by
    funext t
    conv_lhs => rw [← b.sum_repr (w t), map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [e]
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hw (b.coord i)).mul (dRho_real D j hE (rl D j W) (b i) ℓ)
  convert hs using 1
  all_goals try rfl
  rw [Finset.sum_add_distrib]
  have e1 : d ℓ = ∑ i, d (b.coord i) * ℓ (ρi (kap D j W 0) (b i)) := by
    rw [kap_zero, map_one]
    have := congrArg d (b.sum_dual_apply_smul_coord ℓ)
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have e2 : dRho D ρi (rl D j W) (w 0) ℓ = ∑ i, b.coord i (w 0) * dRho D ρi (rl D j W) (b i) ℓ := by
    rw [← dRho_sum D j hE]
    congr 1
    exact (b.sum_repr (w 0)).symm
  rw [e1, e2]
  rfl

end cart

end ArtinGaloisProofs.drd
