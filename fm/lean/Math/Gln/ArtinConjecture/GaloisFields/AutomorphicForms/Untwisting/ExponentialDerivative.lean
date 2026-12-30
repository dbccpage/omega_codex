import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.PoincareLemma
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.Augmentation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix Matrix.Norms.Operator

namespace ArtinGaloisProofs.AutomorphicUntwisting
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]

def coordinatewiseExp (Z : ComplexLieAlgebraCoordinates D) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => ArtinGaloisProofs.GaloisConjugateCochains.matrixExpUnit D (Z ι)

theorem unitExp_eq_exp (A : Matrix (Fin D.N) (Fin D.N) ℂ) : eU D A = ArtinGaloisProofs.GaloisConjugateCochains.matrixExpUnit D A :=
  Units.ext (Classical.epsilon_spec
    (p := fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A)
    ⟨ArtinGaloisProofs.GaloisConjugateCochains.matrixExpUnit D A, rfl⟩)

theorem coordinatewiseExp_zero : coordinatewiseExp (D := D) 0 = 1 :=
  funext fun _ => Units.ext NormedSpace.exp_zero

theorem coordinatewiseExp_inv (Z : ComplexLieAlgebraCoordinates D) : (coordinatewiseExp Z)⁻¹ = coordinatewiseExp (-Z) :=
  funext fun ι => Units.ext (ArtinGaloisProofs.GaloisConjugateCochains.inv_matrixExpUnit_val D (Z ι))

theorem twistingFactor_mul (ι : D.K →+* ℂ) (x y : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι (x * y) = twistedInfiniteCoordinate D j ι x * twistedInfiniteCoordinate D j ι y := by
  rw [ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite, ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite, ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite]
  split_ifs <;> simp only [map_mul]

theorem twc_mul_ex_eq_mul_expT (x : RamanujanSelberg.G D.K D.N) (Y : RealLieAlgebraCoordinates D j) :
    (fun ι => twistedInfiniteCoordinate D j ι (x * ex D j Y)) = (fun ι => twistedInfiniteCoordinate D j ι x) * coordinatewiseExp (rl D j Y) := by
  funext ι
  rw [twistingFactor_mul, Pi.mul_apply]
  congr 1
  exact Units.ext ((ArtinGaloisProofs.GaloisConjugateCochains.ex_spec D j Y).2 ι)

theorem twistingFactor_finitePart {u : FiniteAdelicGL₁₁ D} {h : RamanujanSelberg.G D.K D.N} (hh : IsFinPartA D u h) (ι : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι h = 1 := by
  have e : Matrix.GeneralLinearGroup.map (ArtinGaloisProofs.GaloisConjugateCochains.cI ι) h = 1 := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    show ext D ι ((h.val a b).1 (InfinitePlace.mk ι)) = _
    rw [(hh a b).1, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact map_one _
    · exact map_zero _
  rw [ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite, e]
  split_ifs <;> simp only [map_one]

def rlC : RealLieAlgebraCoordinates D j →L[ℝ] ComplexLieAlgebraCoordinates D := LinearMap.toContinuousLinearMap
  { toFun := fun Y => rl D j Y
    map_add' := fun Y Y' => funext fun ι => ArtinGaloisProofs.GaloisConjugateCochains.realToLie_add D j Y Y' ι
    map_smul' := fun c Y => funext fun ι => ArtinGaloisProofs.GaloisConjugateCochains.realToLie_smul D j c Y ι }

theorem realInclusionCLM_apply (Y : RealLieAlgebraCoordinates D j) : rlC j Y = rl D j Y := rfl

theorem rl_add_I_smul_rl (Z : ComplexLieAlgebraCoordinates D) : rl D j (Y1 D j Z) + Complex.I • rl D j (Y2 D j Z) = Z := by
  funext ι
  ext p q
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ArtinGaloisProofs.GaloisConjugateCochains.realToLie_realPart, ArtinGaloisProofs.GaloisConjugateCochains.realToLie_imagPart, Matrix.sub_apply, Matrix.conjTranspose_apply]
  field_simp
  ring

variable {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

def co (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (v : V) (ℓ : Module.Dual ℂ V) (Z : ComplexLieAlgebraCoordinates D) : ℂ :=
  ℓ (ρi (coordinatewiseExp Z) v)

theorem contDiff_entry (ι : D.K →+* ℂ) (a b : Fin D.N) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Z : ComplexLieAlgebraCoordinates D => NormedSpace.exp (Z ι) a b) := by
  have hx : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (NormedSpace.exp : Matrix (Fin D.N) (Fin D.N) ℂ → Matrix (Fin D.N) (Fin D.N) ℂ) :=
    contDiff_iff_contDiffAt.2 fun A => (NormedSpace.exp_analytic (𝕂 := ℂ) A).contDiffAt
  have he : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun M : Matrix (Fin D.N) (Fin D.N) ℂ => M a b) :=
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix (Fin D.N) (Fin D.N) ℂ →ₗ[ℂ] ℂ)).contDiff
  exact he.comp (hx.comp (contDiff_apply ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) ι))

theorem contDiff_eval (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Z : ComplexLieAlgebraCoordinates D => MvPolynomial.eval (fun x => NormedSpace.exp (Z x.1) x.2.1 x.2.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const (c := c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p s hp => simpa using hp.mul (contDiff_entry s.1 s.2.1 s.2.2)

theorem contDiff_co (hext : IsArchimedeanExtension D j σ ρi) (v : V) (ℓ : Module.Dual ℂ V) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (co ρi v ℓ) := by
  obtain ⟨P, m, hP⟩ := hext.2 v ℓ
  have e : co ρi v ℓ = fun Z : ComplexLieAlgebraCoordinates D =>
      MvPolynomial.eval (fun x => NormedSpace.exp (Z x.1) x.2.1 x.2.2) P *
      ((∏ ι, ((NormedSpace.exp (Z ι)).det) ^ m))⁻¹ := funext fun Z => by
    rw [co, hP, div_eq_mul_inv]; rfl
  rw [e]
  refine (contDiff_eval P).mul (ContDiff.inv ?_ fun Z => ?_)
  · refine contDiff_prod fun ι _ => ContDiff.pow ?_ m
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun p _ => contDiff_const.mul (contDiff_prod fun a _ => contDiff_entry ι _ _)
  · exact Finset.prod_ne_zero_iff.2 fun ι _ =>
      pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp (Z ι))).ne_zero

theorem dRho_eq (hext : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (w : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi Z w ℓ = fderiv ℂ (co ρi w ℓ) 0 Z := by
  have e : (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) w)) = fun s : ℂ => co ρi w ℓ (s • Z) :=
    funext fun s => by simp only [unitExp_eq_exp]; rfl
  have h : HasFDerivAt (co ρi w ℓ) (fderiv ℂ (co ρi w ℓ) 0) ((0 : ℂ) • Z) := by
    rw [zero_smul]
    exact ((contDiff_co j hext w ℓ).differentiable ArtinGaloisProofs.GaloisConjugateCochains.top_ne_zero' _).hasFDerivAt
  have := h.comp_hasDerivAt (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).smul_const Z)
  unfold dRho
  rw [e]
  refine this.deriv.trans ?_
  exact congrArg (fderiv ℂ (co ρi w ℓ) 0) (one_smul ℂ Z)

theorem contDiff_matrixCoeff_comp_linear (hext : IsArchimedeanExtension D j σ ρi) (v : V) (ℓ : Module.Dual ℂ V) (L : RealLieAlgebraCoordinates D j →L[ℝ] ComplexLieAlgebraCoordinates D) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => co ρi v ℓ (L Y)) :=
  ((contDiff_co j hext v ℓ).restrict_scalars ℝ).comp L.contDiff

theorem fderiv_matrixCoeff_eq_derivedRep (hext : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (w : V) (ℓ : Module.Dual ℂ V) :
    fderiv ℝ (fun Y : RealLieAlgebraCoordinates D j => co ρi w ℓ (rlC j Y)) 0 (Y1 D j Z)
      + Complex.I * fderiv ℝ (fun Y : RealLieAlgebraCoordinates D j => co ρi w ℓ (rlC j Y)) 0 (Y2 D j Z) = dRho D ρi Z w ℓ := by
  have h : HasFDerivAt (co ρi w ℓ) (fderiv ℂ (co ρi w ℓ) 0) (rlC j 0) := by
    rw [map_zero]
    exact ((contDiff_co j hext w ℓ).differentiable ArtinGaloisProofs.GaloisConjugateCochains.top_ne_zero' _).hasFDerivAt
  have hd := ((h.restrictScalars ℝ).comp (0 : RealLieAlgebraCoordinates D j) (rlC j).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  rw [hd, dRho_eq j hext]
  refine Eq.trans ?_ (congrArg (fderiv ℂ (co ρi w ℓ) 0) (rl_add_I_smul_rl j Z))
  exact ((map_add (fderiv ℂ (co ρi w ℓ) 0) _ _).trans (congrArg (_ + ·)
    (map_smul (fderiv ℂ (co ρi w ℓ) 0) Complex.I _))).symm

theorem repr_sum [Module.Finite ℂ V] (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (A : V →ₗ[ℂ] ℂ) (v : V) : A v = ∑ k, A (b k) * b.coord k v := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]

theorem smooth_mul [Module.Finite ℂ V] (hext : IsArchimedeanExtension D j σ ρi) (L : RealLieAlgebraCoordinates D j →L[ℝ] ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V)
    (f : RealLieAlgebraCoordinates D j → V)
    (hf : ∀ m : Module.Dual ℂ V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => m (f Y))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => ℓ (ρi (coordinatewiseExp (L Y)) (f Y))) := by
  let b := Module.finBasis ℂ V
  have e : (fun Y => ℓ (ρi (coordinatewiseExp (L Y)) (f Y))) = fun Y => ∑ k, co ρi (b k) ℓ (L Y) * b.coord k (f Y) :=
    funext fun Y => repr_sum b (ℓ ∘ₗ ρi (coordinatewiseExp (L Y))) (f Y)
  rw [e]
  exact ContDiff.sum fun k _ => (contDiff_matrixCoeff_comp_linear j hext _ _ L).mul (hf (b.coord k))

theorem fderiv_mul_co [Module.Finite ℂ V] (hext : IsArchimedeanExtension D j σ ρi) (ℓ : Module.Dual ℂ V)
    (f : RealLieAlgebraCoordinates D j → V)
    (hf : ∀ m : Module.Dual ℂ V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => m (f Y))) (Y : RealLieAlgebraCoordinates D j) :
    fderiv ℝ (fun Y => ℓ (ρi (coordinatewiseExp (rl D j Y)) (f Y))) 0 Y =
      fderiv ℝ (fun Y => ℓ (f Y)) 0 Y + fderiv ℝ (fun Y => co ρi (f 0) ℓ (rlC j Y)) 0 Y := by
  let b := Module.finBasis ℂ V
  have hc : ∀ k, DifferentiableAt ℝ (fun Y => b.coord k (f Y)) 0 :=
    fun k => (hf (b.coord k)).differentiable ArtinGaloisProofs.GaloisConjugateCochains.top_ne_zero' 0
  have hg : ∀ k, DifferentiableAt ℝ (fun Y => co ρi (b k) ℓ (rlC j Y)) 0 :=
    fun k => (contDiff_matrixCoeff_comp_linear j hext _ _ (rlC j)).differentiable ArtinGaloisProofs.GaloisConjugateCochains.top_ne_zero' 0
  have e1 : (fun Y => ℓ (ρi (coordinatewiseExp (rl D j Y)) (f Y))) =
      fun Y => ∑ k, co ρi (b k) ℓ (rlC j Y) * b.coord k (f Y) :=
    funext fun Y => repr_sum b (ℓ ∘ₗ ρi (coordinatewiseExp (rl D j Y))) (f Y)
  have e2 : (fun Y => ℓ (f Y)) = fun Y => ∑ k, co ρi (b k) ℓ (rlC j 0) * b.coord k (f Y) := by
    funext Y
    simp only [co, map_zero, coordinatewiseExp_zero, map_one, Module.End.one_apply]
    exact repr_sum b ℓ (f Y)
  have e3 : (fun Y => co ρi (f 0) ℓ (rlC j Y)) =
      fun Y => ∑ k, co ρi (b k) ℓ (rlC j Y) * b.coord k (f 0) :=
    funext fun Y => repr_sum b (ℓ ∘ₗ ρi (coordinatewiseExp (rlC j Y))) (f 0)
  rw [e1, e2, e3, fderiv_fun_sum (A := fun k Y => co ρi (b k) ℓ (rlC j Y) * b.coord k (f Y))
      fun k _ => (hg k).mul (hc k),
    fderiv_fun_sum (A := fun k Y => co ρi (b k) ℓ (rlC j 0) * b.coord k (f Y))
      fun k _ => (hc k).const_mul _,
    fderiv_fun_sum (A := fun k Y => co ρi (b k) ℓ (rlC j Y) * b.coord k (f 0))
      fun k _ => (hg k).mul_const _]
  simp only [ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul (hg k) (hc k), fderiv_const_mul (hc k), fderiv_mul_const (hg k)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]

end ArtinGaloisProofs.AutomorphicUntwisting
