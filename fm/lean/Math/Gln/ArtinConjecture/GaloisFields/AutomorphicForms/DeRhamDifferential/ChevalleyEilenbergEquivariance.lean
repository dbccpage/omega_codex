import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.ChevalleyEilenbergLinearity
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def cW (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : RealLieAlgebraCoordinates D j →L[ℝ] RealLieAlgebraCoordinates D j := LinearMap.toContinuousLinearMap
  { toFun := fun Y ι a b => ((((κ ι.1)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) * Matrix.of (Y ι) *
      ((κ ι.1 : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)) a b
    map_add' := fun Y Y' => by
      funext ι a b
      simp only [Pi.add_apply]
      rw [show Matrix.of (Y ι + Y' ι) = Matrix.of (Y ι) + Matrix.of (Y' ι) from rfl, Matrix.mul_add, Matrix.add_mul]
      rfl
    map_smul' := fun c Y => by
      funext ι a b
      simp only [Pi.smul_apply, RingHom.id_apply]
      rw [show Matrix.of (c • Y ι) = c • Matrix.of (Y ι) from rfl, Matrix.mul_smul, Matrix.smul_mul]
      rfl }

theorem of_cW_eq_conj (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (Y : RealLieAlgebraCoordinates D j) (ι : EmbeddingsInPhi D j) :
    Matrix.of (cW D j κ Y ι) = (((κ ι.1)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) * Matrix.of (Y ι) *
      ((κ ι.1 : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) := rfl

theorem finOne_K {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} {h : RamanujanSelberg.G D.K D.N} (hh : IsInfK D j κ h) : FinOne D h :=
  (finOne_iff D h).mpr hh.1

theorem exp_mul_eq_mul_exp_conj_of_isInfK {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} {h : RamanujanSelberg.G D.K D.N} (hh : IsInfK D j κ h) (Y : RealLieAlgebraCoordinates D j) :
    ex D j Y * h = h * ex D j (cW D j κ Y) := by
  refine eq_of_twistedCoord_eq_on_cmType D j (finOne_mul D (ex_fin D j _) (finOne_K D j hh)) (finOne_mul D (finOne_K D j hh) (ex_fin D j _))
    fun ι hι => ?_
  rw [twistedCoord_mul_eq, twistedCoord_mul_eq, twistedCoord_archExp, twistedCoord_archExp, hh.2]
  ext1
  simp only [Units.val_mul, expGL_val, lieComponent_eq_of_mem_cmType D j _ ι hι]
  rw [of_cW_eq_conj, Matrix.exp_units_conj', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

theorem realDeriv_rightTranslate {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} {h : RamanujanSelberg.G D.K D.N} (hh : IsInfK D j κ h)
    {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (fun y => F (y * h)) W x = rightDerivative₃ D j F (cW D j κ W) (x * h) := by
  unfold rightDerivative₃
  have e : (fun Y : RealLieAlgebraCoordinates D j => F (x * ex D j Y * h)) = (fun Y => F (x * h * ex D j Y)) ∘ cW D j κ := by
    funext Y; simp only [Function.comp_apply]; rw [mul_assoc, exp_mul_eq_mul_exp_conj_of_isInfK D j hh, ← mul_assoc]
  rw [e]
  have hG := ((hF (x * h)).differentiable (by simp) 0).hasFDerivAt
  rw [← map_zero (cW D j κ)] at hG
  rw [(hG.comp (0 : RealLieAlgebraCoordinates D j) (cW D j κ).hasFDerivAt).fderiv, map_zero]
  rfl

theorem conjTranspose_eq_inv_of_mem_unitaryGroup {κ : GL (Fin D.N) ℂ} (hu : (κ : Matrix (Fin D.N) (Fin D.N) ℂ) ∈ Matrix.unitaryGroup (Fin D.N) ℂ) :
    (κ : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ = ((κ⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv h]

theorem of_Y1_eq_half_smul_sub_conjTranspose (Z : ComplexLieAlgebraCoordinates D) (ι : EmbeddingsInPhi D j) : Matrix.of (Y1 D j Z ι) = (1 / 2 : ℂ) • (Z ι.1 - (Z (cj D ι.1))ᴴ) := by
  ext a b; simp [Y1]; ring

theorem Y2_of (Z : ComplexLieAlgebraCoordinates D) (ι : EmbeddingsInPhi D j) :
    Matrix.of (Y2 D j Z ι) = (1 / (2 * Complex.I) : ℂ) • (Z ι.1 + (Z (cj D ι.1))ᴴ) := by
  ext a b; simp [Y2, Complex.inv_I]
  try ring_nf
  try simp only [Complex.inv_I]
  try ring

theorem conj_back (U Ui : Matrix (Fin D.N) (Fin D.N) ℂ) (hUi : Ui * U = 1) (hUh : Uᴴ = Ui) (c : ℂ) (s : ℂ)
    (Z Z' : Matrix (Fin D.N) (Fin D.N) ℂ) :
    Ui * (c • (U * Z * Ui + s • (U * Z' * Ui)ᴴ)) * U = c • (Z + s • Z'ᴴ) := by
  have hUih : Uiᴴ = U := by rw [← hUh, Matrix.conjTranspose_conjTranspose]
  have h1 : ∀ X : Matrix (Fin D.N) (Fin D.N) ℂ, Ui * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hUi, Matrix.one_mul]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hUh, hUih]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1, hUi, Matrix.mul_one]

theorem cW_Y1_ad {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} (hκ : InUnitaryCompactSubgroup D κ) (Z : ComplexLieAlgebraCoordinates D) :
    cW D j κ (Y1 D j (ad D κ Z)) = Y1 D j Z := by
  funext ι a b
  have key : Matrix.of (cW D j κ (Y1 D j (ad D κ Z)) ι) = Matrix.of (Y1 D j Z ι) := by
    rw [of_cW_eq_conj, of_Y1_eq_half_smul_sub_conjTranspose, of_Y1_eq_half_smul_sub_conjTranspose]
    simp only [ad, (hκ ι.1).1]
    have := conj_back D _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) (conjTranspose_eq_inv_of_mem_unitaryGroup D (hκ ι.1).2)
      (1 / 2 : ℂ) (-1) (Z ι.1) (Z (cj D ι.1))
    simpa [sub_eq_add_neg] using this
  exact congrArg (fun M => M a b) key

theorem cW_Y2_ad {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} (hκ : InUnitaryCompactSubgroup D κ) (Z : ComplexLieAlgebraCoordinates D) :
    cW D j κ (Y2 D j (ad D κ Z)) = Y2 D j Z := by
  funext ι a b
  have key : Matrix.of (cW D j κ (Y2 D j (ad D κ Z)) ι) = Matrix.of (Y2 D j Z ι) := by
    rw [of_cW_eq_conj, Y2_of, Y2_of]
    simp only [ad, (hκ ι.1).1]
    have := conj_back D _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) (conjTranspose_eq_inv_of_mem_unitaryGroup D (hκ ι.1).2)
      (1 / (2 * Complex.I) : ℂ) 1 (Z ι.1) (Z (cj D ι.1))
    simpa using this
  exact congrArg (fun M => M a b) key

theorem complexDeriv_rightTranslate_adjoint {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} (hκ : InUnitaryCompactSubgroup D κ) {h : RamanujanSelberg.G D.K D.N} (hh : IsInfK D j κ h)
    {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => F (y * h)) (ad D κ Z) x = dC D j F Z (x * h) := by
  unfold dC; rw [realDeriv_rightTranslate D j hh hF, realDeriv_rightTranslate D j hh hF, cW_Y1_ad D j hκ, cW_Y2_ad D j hκ]

theorem bracket_adjoint_adjoint (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (a b : ComplexLieAlgebraCoordinates D) :
    complexLieBracket D (ad D κ a) (ad D κ b) = ad D κ (complexLieBracket D a b) := by
  funext ι
  have h1 : ∀ X : Matrix (Fin D.N) (Fin D.N) ℂ, (((κ ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) *
      ((κ ι : GL (Fin D.N) ℂ) * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  simp only [complexLieBracket, ad, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1]

section props
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem chevalleyEilenbergValue_adjoint_equivariant {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n)
    (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hκ : InUnitaryCompactSubgroup D κ) (h : RamanujanSelberg.G D.K D.N) (hh : IsInfK D j κ h)
    (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n ω (fun m => ad D κ (X m)) ℓ x = diagonalChevalleyEilenbergValue D j ρi n ω X (ℓ ∘ₗ ρi κ) (x * h) := by
  have eq : ∀ (X' : Fin n → ComplexLieAlgebraCoordinates D) y, ω (fun m => ad D κ (X' m)) y = ρi κ (ω X' (y * h)) :=
    fun X' y => hω.2.2.2 κ hκ h hh X' y
  unfold diagonalChevalleyEilenbergValue
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : Fin.removeNth i (fun m => ad D κ (X m)) = fun m => ad D κ (Fin.removeNth i X m) := rfl
    rw [e1]
    simp only [eq]
    congr 1
    rw [show (fun y => ℓ ((ρi κ) (ω (Fin.removeNth i X) (y * h)))) =
      fun y => (fun y => (ℓ ∘ₗ ρi κ) (ω (Fin.removeNth i X) y)) (y * h) from rfl,
      complexDeriv_rightTranslate_adjoint D j hκ hh (hω.2.1 _ _), dRho_K]
  · cases n with
    | zero => simp [chevalleyEilenbergPairTerm]
    | succ k =>
      have e2 : ∀ (i m : Fin (k + 2)) (q : Fin (k + 1)),
          ω (Fin.cons (complexLieBracket D (ad D κ (X i)) (ad D κ (X m)))
            (Fin.removeNth q (Fin.removeNth i (fun m => ad D κ (X m))))) x =
          ρi κ (ω (Fin.cons (complexLieBracket D (X i) (X m)) (Fin.removeNth q (Fin.removeNth i X))) (x * h)) := by
        intro i m q
        rw [bracket_adjoint_adjoint, ← eq]
        refine congrArg (fun T => ω T x) ?_
        funext p
        cases p using Fin.cases <;> rfl
      simp only [chevalleyEilenbergPairTerm, e2, map_sum, apply_ite, map_zero, map_smul, LinearMap.comp_apply]

end props

end ArtinGaloisProofs.drd
