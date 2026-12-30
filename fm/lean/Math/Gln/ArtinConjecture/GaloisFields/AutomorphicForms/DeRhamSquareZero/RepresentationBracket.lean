import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergFormula
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
namespace ArtinGaloisProofs.DerivedRepresentationSecondOrder

theorem hasDerivAt_exp_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    HasDerivAt (fun s : ℂ => NormedSpace.exp (s • A) a b) (A a b) 0 := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) A (0 : ℂ)
  have h2 := (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℂ ℂ a b)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, Function.comp_def,
    LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply] at h2
  exact h2

theorem deriv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (H : E → ℂ) {p : E}
    (hs : ContDiffAt ℂ 2 H p) {u w : ℂ → E} (hp : u 0 = p) {u' w' : E} (hu : HasDerivAt u u' 0)
    (hw : HasDerivAt w w' 0) :
    deriv (fun t => fderiv ℂ H (u t) (w t)) 0 =
      fderiv ℂ (fderiv ℂ H) p u' (w 0) + fderiv ℂ H p w' := by
  subst hp
  have hG := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact ((hG.comp_hasDerivAt 0 hu).clm_apply hw).deriv

variable {B : Base} (D : Datum B)

abbrev InfiniteCoordinateSpace : Type := (D.K →+* ℂ) → Fin D.N → Fin D.N → ℂ

def ev (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : InfiniteCoordinateSpace D :=
  fun ι a b => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) a b

def eg (Z : ComplexLieAlgebraCoordinates D) (s : ℂ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => eU D (s • Z ι)

theorem coe_eg_eq_exp_smul (Z : ComplexLieAlgebraCoordinates D) (s : ℂ) (ι : D.K →+* ℂ) :
    (eg D Z s ι : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (s • Z ι) :=
  Classical.epsilon_spec (p := fun u : GL (Fin D.N) ℂ =>
    (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (s • Z ι))
    ⟨(Matrix.isUnit_exp _).unit, rfl⟩

theorem eg_zero_eq_one (Z : ComplexLieAlgebraCoordinates D) : eg D Z 0 = 1 := by
  funext ι
  apply Units.ext
  rw [coe_eg_eq_exp_smul]
  simp [NormedSpace.exp_zero]

theorem hasDerivAt_ev_eg (Z : ComplexLieAlgebraCoordinates D) :
    HasDerivAt (fun s => ev D (eg D Z s)) (fun ι a b => Z ι a b : InfiniteCoordinateSpace D) 0 :=
  hasDerivAt_pi.2 fun ι => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
    simpa [ev, coe_eg_eq_exp_smul] using hasDerivAt_exp_smul_entry (Z ι) a b

def mz (Z : ComplexLieAlgebraCoordinates D) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : InfiniteCoordinateSpace D :=
  fun ι a b => (Z ι * (k ι : Matrix (Fin D.N) (Fin D.N) ℂ)) a b

theorem hasDerivAt_ev_eg_mul (Z : ComplexLieAlgebraCoordinates D) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    HasDerivAt (fun s => ev D (eg D Z s * k)) (mz D Z k) 0 :=
  hasDerivAt_pi.2 fun ι => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
    simp only [ev, mz, Pi.mul_apply, Units.val_mul, coe_eg_eq_exp_smul, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_exp_smul_entry (Z ι) a c).mul_const _

theorem hasDerivAt_mz_eg (Z Z' : ComplexLieAlgebraCoordinates D) :
    HasDerivAt (fun t => mz D Z (eg D Z' t)) (fun ι a b => (Z ι * Z' ι) a b : InfiniteCoordinateSpace D) 0 :=
  hasDerivAt_pi.2 fun ι => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
    simp only [mz, coe_eg_eq_exp_smul, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_exp_smul_entry (Z' ι) c b).const_mul _

theorem eval_smooth {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun x : σ → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const (c := a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

theorem det_smooth (ι : D.K →+* ℂ) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun M : InfiniteCoordinateSpace D => (Matrix.of (M ι)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContDiff.sum fun p _ => contDiff_const.mul (contDiff_prod fun a _ =>
    contDiff_apply_apply ℂ ℂ (p a) a |>.comp (contDiff_apply ℂ (Fin D.N → Fin D.N → ℂ) ι))

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (j : DworkFamily.St.Qb →+* ℂ) (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem coeff_smooth (h : IsArchimedeanExtension D j σ ρi) (v : V) (ℓ : Module.Dual ℂ V) :
    ∃ H : InfiniteCoordinateSpace D → ℂ, (∀ k, ℓ (ρi k v) = H (ev D k)) ∧ ∀ k, ContDiffAt ℂ 2 H (ev D k) := by
  obtain ⟨P, m, hP⟩ := h.2 v ℓ
  refine ⟨fun M => MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2) P /
    ∏ ι, (Matrix.of (M ι)).det ^ m, fun k => hP k, fun k => ?_⟩
  refine ContDiffAt.div ?_ ?_ ?_
  · have hc : ContDiff ℂ 2 (fun M : InfiniteCoordinateSpace D => fun x : (D.K →+* ℂ) × Fin D.N × Fin D.N => M x.1 x.2.1 x.2.2) :=
      contDiff_pi.2 fun x => (contDiff_apply_apply ℂ ℂ x.2.1 x.2.2).comp
        (contDiff_apply ℂ (Fin D.N → Fin D.N → ℂ) x.1)
    exact ((eval_smooth P 2).comp hc).contDiffAt
  · exact (contDiff_prod fun ι _ => (det_smooth D ι 2).pow m).contDiffAt
  · exact Finset.prod_ne_zero_iff.2 fun ι _ =>
      pow_ne_zero m ((Matrix.isUnit_iff_isUnit_det _).1 (k ι).isUnit).ne_zero

theorem hasDerivAt_matrix_coefficient_eg (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) (H : InfiniteCoordinateSpace D → ℂ)
    (hH : ∀ k, ℓ (ρi k v) = H (ev D k)) (hs : ∀ k, ContDiffAt ℂ 2 H (ev D k))
    (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    HasDerivAt (fun s => ℓ (ρi (eg D Z s) (ρi k v))) (fderiv ℂ H (ev D k) (mz D Z k)) 0 := by
  have e1 : (fun s => ℓ (ρi (eg D Z s) (ρi k v))) = fun s => H (ev D (eg D Z s * k)) := by
    funext s
    rw [← hH, map_mul]
    rfl
  rw [e1]
  exact ((hs k).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_ev_eg_mul D Z k)
    (by simp [eg_zero_eq_one])

theorem diff_coeff (h : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    DifferentiableAt ℂ (fun s => ℓ (ρi (eg D Z s) v)) 0 := by
  obtain ⟨H, hH, hs⟩ := coeff_smooth D j σ ρi h v ℓ
  simpa using (hasDerivAt_matrix_coefficient_eg D ρi Z v ℓ H hH hs 1).differentiableAt

theorem dRho_eq (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi Z v ℓ = deriv (fun s => ℓ (ρi (eg D Z s) v)) 0 := rfl

theorem second (Z Z' : ComplexLieAlgebraCoordinates D) (v : V) (ℓ ℓZ : Module.Dual ℂ V) (H : InfiniteCoordinateSpace D → ℂ)
    (hH : ∀ k, ℓ (ρi k v) = H (ev D k)) (hs : ∀ k, ContDiffAt ℂ 2 H (ev D k))
    (hZ : ∀ w, dRho D ρi Z w ℓ = ℓZ w) :
    dRho D ρi Z' v ℓZ = fderiv ℂ (fderiv ℂ H) (ev D 1) (fun ι a b => Z' ι a b) (fun ι a b => Z ι a b)
      + fderiv ℂ H (ev D 1) (fun ι a b => (Z ι * Z' ι) a b) := by
  have e1 : (fun t => ℓZ (ρi (eg D Z' t) v)) =
      fun t => fderiv ℂ H (ev D (eg D Z' t)) (mz D Z (eg D Z' t)) := by
    funext t
    rw [← hZ, dRho_eq, (hasDerivAt_matrix_coefficient_eg D ρi Z v ℓ H hH hs _).deriv]
  have hm : mz D Z (eg D Z' 0) = fun ι a b => Z ι a b := by
    funext ι a b
    simp [mz, eg_zero_eq_one]
  rw [dRho_eq, e1, deriv_apply H (hs 1) (congrArg (ev D) (eg_zero_eq_one D Z')) (hasDerivAt_ev_eg D Z') (hasDerivAt_mz_eg D Z Z'), hm]

end ArtinGaloisProofs.DerivedRepresentationSecondOrder

open ArtinGaloisProofs.DerivedRepresentationSecondOrder in
theorem ArtinGalois.HarmonicFormComparison.derivedRepBracket_holds : ArtinGalois.HarmonicFormComparison.DerivedRepBracket := by
  unfold ArtinGalois.HarmonicFormComparison.DerivedRepBracket
  intro B D j V _ _ σ ρi h
  have hd := diff_coeff D j σ ρi h
  refine ⟨fun Z ℓ => ?_, fun Z v ℓ ℓ' => ?_, fun Z v c ℓ => ?_, fun Z Z' ℓ ℓZ ℓZ' hZ hZ' v => ?_⟩
  · refine ⟨{ toFun := fun v => dRho D ρi Z v ℓ, map_add' := fun v w => ?_, map_smul' := fun c v => ?_ },
      fun v => rfl⟩
    · simp only [dRho_eq, map_add]
      exact deriv_fun_add (hd Z v ℓ) (hd Z w ℓ)
    · simp only [dRho_eq, map_smul, smul_eq_mul, RingHom.id_apply]
      exact deriv_const_mul c (hd Z v ℓ)
  · simp only [dRho_eq, LinearMap.add_apply]
    exact deriv_fun_add (hd Z v ℓ) (hd Z v ℓ')
  · simp only [dRho_eq, LinearMap.smul_apply, smul_eq_mul]
    exact deriv_const_mul c (hd Z v ℓ)
  · obtain ⟨H, hH, hs⟩ := coeff_smooth D j σ ρi h v ℓ
    have hb : dRho D ρi (complexLieBracket D Z Z') v ℓ =
        fderiv ℂ H (ev D 1) (fun ι a b => (Z ι * Z' ι - Z' ι * Z ι) a b) := by
      have := (hasDerivAt_matrix_coefficient_eg D ρi (complexLieBracket D Z Z') v ℓ H hH hs 1).deriv
      have hm : mz D (complexLieBracket D Z Z') 1 = fun ι a b => (Z ι * Z' ι - Z' ι * Z ι) a b := by
        funext ι a b
        simp [mz, complexLieBracket]
      simpa [dRho_eq, hm] using this
    rw [second D ρi Z Z' v ℓ ℓZ H hH hs hZ, second D ρi Z' Z v ℓ ℓZ' H hH hs hZ', hb,
      ((hs 1).isSymmSndFDerivAt (by simp)).eq]
    rw [add_sub_add_left_eq_sub, ← map_sub]
    rfl
