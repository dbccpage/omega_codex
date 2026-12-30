import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.DerivativeSmoothness
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix Matrix.Norms.Operator
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def co (x : (D.K →+* ℂ) × Fin D.N × Fin D.N) : ComplexLieAlgebraCoordinates D →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun M => M x.1 x.2.1 x.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem co_apply (x : (D.K →+* ℂ) × Fin D.N × Fin D.N) (M : ComplexLieAlgebraCoordinates D) : co D x M = M x.1 x.2.1 x.2.2 := rfl

theorem poly_diff (Q : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) :
    Differentiable ℂ (fun M : ComplexLieAlgebraCoordinates D => MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := hp.add hq
    simp only [MvPolynomial.eval_add]
    exact this
  | mul_X p x hp =>
    have := hp.mul (co D x).differentiable
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact this

theorem det_diff (ι : D.K →+* ℂ) : Differentiable ℂ (fun M : ComplexLieAlgebraCoordinates D => (M ι).det) := by
  have e : (fun M : ComplexLieAlgebraCoordinates D => (M ι).det) = fun M => ∑ σ : Equiv.Perm (Fin D.N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, co D (ι, σ i, i) M := by
    funext M; rw [Matrix.det_apply']; rfl
  rw [e]
  fun_prop

def PolynomialOverDeterminantPower (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) (m : ℕ) (M : ComplexLieAlgebraCoordinates D) : ℂ :=
  MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2) P / ∏ ι, (M ι).det ^ m

theorem differentiableAt_RP_one (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) (m : ℕ) :
    DifferentiableAt ℂ (PolynomialOverDeterminantPower D P m) 1 := by
  have hdi : ∀ ι, Differentiable ℂ (fun M : ComplexLieAlgebraCoordinates D => (M ι).det) := det_diff D
  have hd : Differentiable ℂ (fun M : ComplexLieAlgebraCoordinates D => ∏ ι, (M ι).det ^ m) := by fun_prop
  have h1 : (fun M : ComplexLieAlgebraCoordinates D => ∏ ι, (M ι).det ^ m) 1 ≠ 0 := by simp
  have := ((poly_diff D P).differentiableAt (x := 1)).mul (hd.differentiableAt.inv h1)
  exact this

theorem coe_eU_eq_exp₂ (A : Matrix (Fin D.N) (Fin D.N) ℂ) :
    ((eU D A : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A :=
  Classical.epsilon_spec (p := fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A)
    ⟨eG D A, rfl⟩

def cv (Z : ComplexLieAlgebraCoordinates D) (s : ℂ) : ComplexLieAlgebraCoordinates D := fun ι => NormedSpace.exp (s • Z ι)

theorem hasDerivAt_cv_zero (Z : ComplexLieAlgebraCoordinates D) : HasDerivAt (cv D Z) Z 0 := by
  apply hasDerivAt_pi.mpr
  intro ι
  have := hasDerivAt_exp_smul_const (𝕂 := ℂ) (Z ι) (0 : ℂ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this

theorem cv_zero_eq_one (Z : ComplexLieAlgebraCoordinates D) : cv D Z 0 = 1 := by
  funext ι; simp [cv]

theorem dRho_ex {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (hE : IsArchimedeanExtension D j σ ρi) (v : V) (ℓ : Module.Dual ℂ V) :
    ∃ L : ComplexLieAlgebraCoordinates D →L[ℂ] ℂ, ∀ Z, HasDerivAt (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) v)) (L Z) 0 := by
  obtain ⟨P, m, hP⟩ := hE.2 v ℓ
  refine ⟨fderiv ℂ (PolynomialOverDeterminantPower D P m) 1, fun Z => ?_⟩
  have e : (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) v)) = fun s => PolynomialOverDeterminantPower D P m (cv D Z s) := by
    funext s; rw [hP]; simp only [PolynomialOverDeterminantPower, cv, coe_eU_eq_exp₂]
  rw [e]
  have h1 := differentiableAt_RP_one D P m
  rw [← cv_zero_eq_one D Z] at h1
  have := h1.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hasDerivAt_cv_zero D Z)
  rwa [cv_zero_eq_one] at this

section rho
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem dRho_has (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    HasDerivAt (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) v)) (dRho D ρi Z v ℓ) 0 := by
  obtain ⟨L, hL⟩ := dRho_ex D j σ ρi hE v ℓ
  have := hL Z
  unfold dRho; rw [this.deriv]; exact this

theorem dRho_eqL (hE : IsArchimedeanExtension D j σ ρi) (v : V) (ℓ : Module.Dual ℂ V) :
    ∃ L : ComplexLieAlgebraCoordinates D →L[ℂ] ℂ, ∀ Z, dRho D ρi Z v ℓ = L Z := by
  obtain ⟨L, hL⟩ := dRho_ex D j σ ρi hE v ℓ
  exact ⟨L, fun Z => (hL Z).deriv⟩

theorem dRho_add_l (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ ℓ' : Module.Dual ℂ V) :
    dRho D ρi Z v (ℓ + ℓ') = dRho D ρi Z v ℓ + dRho D ρi Z v ℓ' := by
  have := (dRho_has D j hE Z v ℓ).add (dRho_has D j hE Z v ℓ')
  unfold dRho at *
  exact this.deriv

theorem dRho_smul_l (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (v : V) (c : ℂ) (ℓ : Module.Dual ℂ V) :
    dRho D ρi Z v (c • ℓ) = c * dRho D ρi Z v ℓ := by
  have := (dRho_has D j hE Z v ℓ).const_mul c
  unfold dRho at *
  exact this.deriv

theorem dRho_add_v (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (v v' : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi Z (v + v') ℓ = dRho D ρi Z v ℓ + dRho D ρi Z v' ℓ := by
  have := (dRho_has D j hE Z v ℓ).add (dRho_has D j hE Z v' ℓ)
  have e : (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) (v + v'))) =
      fun s => ℓ (ρi (fun ι => eU D (s • Z ι)) v) + ℓ (ρi (fun ι => eU D (s • Z ι)) v') := by
    funext s; simp
  unfold dRho at *
  rw [e]; exact this.deriv

theorem dRho_smul_v (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (c : ℂ) (v : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi Z (c • v) ℓ = c * dRho D ρi Z v ℓ := by
  have := (dRho_has D j hE Z v ℓ).const_mul c
  have e : (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) (c • v))) =
      fun s => c * ℓ (ρi (fun ι => eU D (s • Z ι)) v) := by
    funext s; simp
  unfold dRho at *
  rw [e]; exact this.deriv

theorem dRho_zero_v (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) : dRho D ρi Z 0 ℓ = 0 := by
  have := dRho_smul_v D j hE Z 0 0 ℓ
  rw [zero_smul, zero_mul] at this; exact this

theorem dRho_add_Z (hE : IsArchimedeanExtension D j σ ρi) (Z Z' : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi (Z + Z') v ℓ = dRho D ρi Z v ℓ + dRho D ρi Z' v ℓ := by
  obtain ⟨L, hL⟩ := dRho_eqL D j hE v ℓ
  rw [hL, hL, hL, map_add]

theorem dRho_smul_Z (hE : IsArchimedeanExtension D j σ ρi) (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi (c • Z) v ℓ = c * dRho D ρi Z v ℓ := by
  obtain ⟨L, hL⟩ := dRho_eqL D j hE v ℓ
  rw [hL, hL, map_smul, smul_eq_mul]

theorem dRho_real (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    HasDerivAt (fun t : ℝ => ℓ (ρi (fun ι => eU D ((t : ℂ) • Z ι)) v)) (dRho D ρi Z v ℓ) 0 := by
  have := dRho_has D j hE Z v ℓ
  rw [← Complex.ofReal_zero] at this
  exact this.comp_ofReal

theorem eU_smul_conj_mul (κ : GL (Fin D.N) ℂ) (s : ℂ) (Z : Matrix (Fin D.N) (Fin D.N) ℂ) :
    eU D (s • ((κ : Matrix (Fin D.N) (Fin D.N) ℂ) * Z * ((κ⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ))) * κ =
      κ * eU D (s • Z) := by
  ext1
  rw [Units.val_mul, Units.val_mul, coe_eU_eq_exp₂, coe_eU_eq_exp₂]
  have e : s • ((κ : Matrix (Fin D.N) (Fin D.N) ℂ) * Z * ((κ⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)) =
      (κ : Matrix (Fin D.N) (Fin D.N) ℂ) * (s • Z) * ((κ⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.exp_units_conj, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

theorem dRho_K (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi (ad D κ Z) (ρi κ v) ℓ = dRho D ρi Z v (ℓ ∘ₗ ρi κ) := by
  unfold dRho
  congr 1
  funext s
  simp only [LinearMap.comp_apply]
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 3
  funext ι
  exact eU_smul_conj_mul D (κ ι) s (Z ι)

end rho

end ArtinGaloisProofs.drd
