import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.ConeFan
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanCone
open ArtinGalois.Z ArtinGalois.OpenConeFanExistence

theorem hermitianCoords_hermitianMatrix {N : ℕ} (x : Fin N → Fin N → ℝ) : un (hm x) = x := by
  funext a b; simp [un, hm]; ring

theorem isHermitian_hermitianMatrix {N : ℕ} (x : Fin N → Fin N → ℝ) : (hm x).IsHermitian := by
  ext a b
  apply Complex.ext <;> simp [hm] <;> ring

theorem hermitianMatrix_hermitianCoords_of_isHermitian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) : hm (un M) = M := by
  ext a b
  have h := hM.apply a b
  have h1 : (M b a).re = (M a b).re := by rw [← h]; simp
  have h2 : (M b a).im = - (M a b).im := by rw [← h]; simp
  apply Complex.ext <;> simp [hm, un, h1, h2] <;> ring

theorem hermitianMatrix_add_distrib {N : ℕ} (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; apply Complex.ext <;> simp [hm] <;> ring

theorem hermitianMatrix_smul_ofReal {N : ℕ} (c : ℝ) (x : Fin N → Fin N → ℝ) : hm (c • x) = (c : ℂ) • hm x := by
  ext a b; apply Complex.ext <;> simp [hm] <;> ring

theorem hermitianCoords_add₂ {N : ℕ} (M M' : Matrix (Fin N) (Fin N) ℂ) : un (M + M') = un M + un M' := by
  funext a b; simp [un]; ring

theorem hermitianCoords_smul₂ {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : un ((c : ℂ) • M) = c • un M := by
  funext a b; simp [un]; ring

theorem hermitianMatrix_zero {N : ℕ} : hm (0 : Fin N → Fin N → ℝ) = 0 := by
  ext a b; simp [hm]

theorem hm_neg {N : ℕ} (x : Fin N → Fin N → ℝ) : hm (-x) = - hm x := by
  ext a b; apply Complex.ext <;> simp [hm] <;> ring

theorem continuous_hm₂ {N : ℕ} : Continuous (hm : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ) := by
  unfold hm
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply]
  fun_prop

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev gm (g : GL (Fin N) K) (σ : X.Φ) : Matrix (Fin N) (Fin N) ℂ := g.val.map σ.1

theorem hermitianMatrix_act_eq (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = gm X g σ * hm (x σ) * (gm X g σ)ᴴ := by
  show hm (un _) = _
  exact hermitianMatrix_hermitianCoords_of_isHermitian _ (isHermitian_mul_mul_conjTranspose _ (isHermitian_hermitianMatrix _))

theorem act_mul (g h : GL (Fin N) K) (x : X.H) : X.act (g * h) x = X.act g (X.act h x) := by
  funext σ
  show un _ = un _
  rw [hermitianMatrix_act_eq]
  congr 1
  simp only [Units.val_mul, Matrix.map_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem act_one (x : X.H) : X.act 1 x = x := by
  funext σ
  show un _ = _
  simp [hermitianCoords_hermitianMatrix]

theorem act_add (g : GL (Fin N) K) (x y : X.H) : X.act g (x + y) = X.act g x + X.act g y := by
  funext σ
  show un _ = un _ + un _
  rw [← hermitianCoords_add₂, Pi.add_apply, hermitianMatrix_add_distrib, Matrix.mul_add, Matrix.add_mul]

theorem act_smul (g : GL (Fin N) K) (c : ℝ) (x : X.H) : X.act g (c • x) = c • X.act g x := by
  funext σ
  show un _ = c • un _
  rw [← hermitianCoords_smul₂, Pi.smul_apply, hermitianMatrix_smul_ofReal, Matrix.mul_smul, Matrix.smul_mul]

def coneActionLinearMap (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' := act_add X g
  map_smul' := act_smul X g

def coneActionLinearEquiv (g : GL (Fin N) K) : X.H ≃ₗ[ℝ] X.H :=
  { coneActionLinearMap X g with
    invFun := X.act g⁻¹
    left_inv := fun x => by
      show X.act g⁻¹ (X.act g x) = x
      rw [← act_mul, inv_mul_cancel, act_one]
    right_inv := fun x => by
      show X.act g (X.act g⁻¹ x) = x
      rw [← act_mul, mul_inv_cancel, act_one] }

def stab (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Subgroup (GL (Fin N) K) :=
  (MulAction.stabilizer (FiniteAdelicGeneralLinear₂ K N) q).comap (iK K N)

theorem mem_stab (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (g : GL (Fin N) K) : g ∈ stab X q ↔ iK K N g • q = q := by
  simp [stab, MulAction.mem_stabilizer_iff]

def stabilizerActionHom (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : stab X q →* (X.H ≃L[ℝ] X.H) where
  toFun g := (coneActionLinearEquiv X g.1).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext (funext fun x => act_one X x)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun x => act_mul X g.1 h.1 x)

theorem stabilizerActionHom_apply (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (g : stab X q) (x : X.H) : stabilizerActionHom X q g x = X.act g.1 x := rfl

end ArtinGaloisProofs.OrderedFanCone
