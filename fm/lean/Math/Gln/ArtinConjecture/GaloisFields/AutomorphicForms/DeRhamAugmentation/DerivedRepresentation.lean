import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamAugmentation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

lemma contDiff_mvPolynomial_eval₂ {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : WithTop ℕ∞} {σ : Type} (P : MvPolynomial σ ℂ) (g : E → σ → ℂ)
    (hg : ∀ i, ContDiff 𝕜 n (fun y => g y i)) : ContDiff 𝕜 n (fun y => MvPolynomial.eval (g y) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff 𝕜 n (fun _ : E => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hg i)

lemma contDiff_det_of_entries₄ {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : WithTop ℕ∞} (F : E → Matrix (Fin D.N) (Fin D.N) ℂ)
    (hF : ∀ a b, ContDiff 𝕜 n (fun y => F y a b)) : ContDiff 𝕜 n (fun y => (F y).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hF _ _)

def Psi (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) (m : ℕ) (M : ComplexLieAlgebraCoordinates D) : ℂ :=
  MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2) P / ∏ ι, (M ι).det ^ m

lemma contDiff_polynomial_div_det_pow {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : WithTop ℕ∞} (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) (m : ℕ)
    (F : E → ComplexLieAlgebraCoordinates D) (hF : ∀ ι a b, ContDiff 𝕜 n (fun y => F y ι a b)) (h0 : ∀ y ι, (F y ι).det ≠ 0) :
    ContDiff 𝕜 n (fun y => Psi D P m (F y)) := by
  unfold Psi
  have hnum := contDiff_mvPolynomial_eval₂ P (fun y (x : (D.K →+* ℂ) × Fin D.N × Fin D.N) => F y x.1 x.2.1 x.2.2)
    (fun x => hF x.1 x.2.1 x.2.2)
  have hden : ContDiff 𝕜 n (fun y => ∏ ι, (F y ι).det ^ m) :=
    contDiff_prod fun ι _ => (contDiff_det_of_entries₄ D (fun y => F y ι) (hF ι)).pow m
  have hne : ∀ y, ∏ ι, (F y ι).det ^ m ≠ 0 := fun y =>
    Finset.prod_ne_zero_iff.mpr fun ι _ => pow_ne_zero _ (h0 y ι)
  simpa [div_eq_mul_inv] using hnum.mul (hden.inv hne)

lemma isArchimedeanExtension_psi {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (w : V) (ℓ : Module.Dual ℂ V) :
    ∃ P m, ∀ k, ℓ (ρi k w) = Psi D P m (fun ι => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ)) := by
  obtain ⟨P, m, h⟩ := hE.2 w ℓ
  exact ⟨P, m, fun k => h k⟩

lemma contDiff_matrix_exp₂ {n : WithTop ℕ∞} : ContDiff ℝ n (fun t : Matrix (Fin D.N) (Fin D.N) ℂ => NormedSpace.exp t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

def matrixEntryLinearMap (𝕜 : Type) [Semiring 𝕜] [Module 𝕜 ℂ] (a b : Fin D.N) : Matrix (Fin D.N) (Fin D.N) ℂ →ₗ[𝕜] ℂ :=
  { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def lgL (ι : D.K →+* ℂ) (a b : Fin D.N) : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ℂ :=
  { toFun := fun M => M ι a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma lieComponent_add (Y Y' : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j (Y + Y') ι = rl D j Y ι + rl D j Y' ι := by
  by_cases h : Phi D j ι
  · rw [lieComponent_of_mem D j _ ι h, lieComponent_of_mem D j _ ι h, lieComponent_of_mem D j _ ι h]; ext a b; simp
  · rw [rl_of_not_phi_eq_neg_conjTranspose D j _ ι h, rl_of_not_phi_eq_neg_conjTranspose D j _ ι h, rl_of_not_phi_eq_neg_conjTranspose D j _ ι h]; ext a b; simp [Matrix.conjTranspose_apply]; ring

def rlL (ι : D.K →+* ℂ) : RealLieAlgebraCoordinates D j →ₗ[ℝ] Matrix (Fin D.N) (Fin D.N) ℂ :=
  { toFun := fun Y => rl D j Y ι, map_add' := fun Y Y' => lieComponent_add D j Y Y' ι,
    map_smul' := fun c Y => by rw [lieComponent_smul]; simp [Complex.coe_smul] }

lemma contDiff_eval_matrixEntries {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : WithTop ℕ∞} (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ)
    (F : E → ComplexLieAlgebraCoordinates D) (hF : ∀ ι a b, ContDiff 𝕜 n (fun y => F y ι a b)) :
    ContDiff 𝕜 n (fun y => MvPolynomial.eval (fun x => F y x.1 x.2.1 x.2.2) P) :=
  contDiff_mvPolynomial_eval₂ P (fun y (x : (D.K →+* ℂ) × Fin D.N × Fin D.N) => F y x.1 x.2.1 x.2.2) (fun x => hF x.1 x.2.1 x.2.2)

lemma contDiff_prod_det_pow {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : WithTop ℕ∞} (m : ℕ)
    (F : E → ComplexLieAlgebraCoordinates D) (hF : ∀ ι a b, ContDiff 𝕜 n (fun y => F y ι a b)) :
    ContDiff 𝕜 n (fun y => ∏ ι, (F y ι).det ^ m) :=
  contDiff_prod fun ι _ => (contDiff_det_of_entries₄ D (fun y => F y ι) (hF ι)).pow m

lemma det_exp_ne (A : Matrix (Fin D.N) (Fin D.N) ℂ) : (NormedSpace.exp A).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)).ne_zero

variable {D j} in
lemma smooth_neg {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (w : V) (ℓ : Module.Dual ℂ V)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun Y : RealLieAlgebraCoordinates D j => ℓ (ρi (fun ι => eU D (-(rl D j Y ι))) w)) := by
  obtain ⟨P, m, h⟩ := isArchimedeanExtension_psi D j hE w ℓ
  have e : (fun Y : RealLieAlgebraCoordinates D j => ℓ (ρi (fun ι => eU D (-(rl D j Y ι))) w)) =
      fun Y => Psi D P m (fun ι => NormedSpace.exp (-(rl D j Y ι))) := by
    funext Y; rw [h]; simp only [coe_eU_eq_exp]
  rw [e]
  have hF : ∀ ι a b, ContDiff ℝ n (fun Y : RealLieAlgebraCoordinates D j => (fun ι => NormedSpace.exp (-(rl D j Y ι))) ι a b) := by
    intro ι a b
    exact (LinearMap.toContinuousLinearMap (matrixEntryLinearMap D ℝ a b)).contDiff.comp
      ((contDiff_matrix_exp₂ D).comp (LinearMap.toContinuousLinearMap (rlL D j ι)).contDiff.neg)
  exact contDiff_polynomial_div_det_pow D P m _ hF (fun Y ι => det_exp_ne D _)

variable {D j} in
lemma core {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (w : V) (ℓ : Module.Dual ℂ V) :
    ∃ L : ComplexLieAlgebraCoordinates D →L[ℂ] ℂ, ∀ A : ComplexLieAlgebraCoordinates D, HasDerivAt (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • A ι)) w)) (L A) 0 := by
  obtain ⟨P, m, h⟩ := isArchimedeanExtension_psi D j hE w ℓ
  have hF : ∀ ι a b, ContDiff ℂ 1 (fun M : ComplexLieAlgebraCoordinates D => M ι a b) := fun ι a b =>
    (LinearMap.toContinuousLinearMap (lgL D ι a b)).contDiff
  have hnum := contDiff_eval_matrixEntries D P (fun M : ComplexLieAlgebraCoordinates D => M) hF
  have hden := contDiff_prod_det_pow D m (fun M : ComplexLieAlgebraCoordinates D => M) hF
  have hne : (∏ ι, ((1 : ComplexLieAlgebraCoordinates D) ι).det ^ m) ≠ 0 := by simp
  have hPsi : Psi D P m = fun M => MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2) P * (∏ ι, (M ι).det ^ m)⁻¹ := by
    funext M; simp [Psi, div_eq_mul_inv]
  have hd : DifferentiableAt ℂ (Psi D P m) 1 := by
    rw [hPsi]
    exact (hnum.contDiffAt.mul (hden.contDiffAt.inv hne)).differentiableAt one_ne_zero
  refine ⟨fderiv ℂ (Psi D P m) 1, fun A => ?_⟩
  have hc : HasDerivAt (fun s : ℂ => fun ι => NormedSpace.exp (s • A ι)) A 0 := by
    refine hasDerivAt_pi.2 fun ι => ?_
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (A ι) 0
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    exact h1
  have hc0 : (fun ι => NormedSpace.exp ((0 : ℂ) • A ι)) = (1 : ComplexLieAlgebraCoordinates D) := by
    funext ι; simp
  have hΨ : HasFDerivAt (Psi D P m) (fderiv ℂ (Psi D P m) 1) ((fun s : ℂ => fun ι => NormedSpace.exp (s • A ι)) 0) := by
    simp only [hc0]; exact hd.hasFDerivAt
  have := hΨ.comp_hasDerivAt (0 : ℂ) hc
  have e : (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • A ι)) w)) =
      Psi D P m ∘ (fun s : ℂ => fun ι => NormedSpace.exp (s • A ι)) := by
    funext s
    rw [h]
    simp only [Function.comp_apply, coe_eU_eq_exp]
  rw [e]; exact this

variable {D j} in
lemma dRho_lin {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (w : V) (ℓ : Module.Dual ℂ V) :
    ∃ L : ComplexLieAlgebraCoordinates D →L[ℂ] ℂ, ∀ A : ComplexLieAlgebraCoordinates D, dRho D ρi A w ℓ = L A ∧
      HasDerivAt (fun t : ℝ => ℓ (ρi (fun ι => eU D ((t : ℂ) • A ι)) w)) (L A) 0 := by
  obtain ⟨L, hL⟩ := core hE w ℓ
  refine ⟨L, fun A => ⟨(hL A).deriv, ?_⟩⟩
  have : HasDerivAt (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • A ι)) w)) (L A) ((0 : ℝ) : ℂ) := by
    simpa using hL A
  exact this.comp_ofReal

end ArtinGaloisProofs.DeRhamAugmentation₂
