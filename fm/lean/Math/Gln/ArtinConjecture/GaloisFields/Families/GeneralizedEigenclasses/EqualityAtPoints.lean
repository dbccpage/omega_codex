import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.Defs
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.GeneralizedEigenclassMatrices
open ArtinGalois.Z ArtinGalois.ZZ

section lift
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} (𝒯 : Tower G)

example : Algebra G.O ℂ_[p] := inferInstance

def mkLim (g : ∀ j, WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R)
    (hg : ∀ j, Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j) (g (j + 1)) = g j) : 𝒯.Lim :=
  ⟨g, by
    simp only [Tower.Lim, Subring.mem_iInf]
    intro j
    rw [RingHom.mem_eqLocus]
    exact hg j⟩

theorem map_tr_one_tmul (F : ∀ j, (𝒯.D j).R) (hF : ∀ j, 𝒯.tr j (F (j + 1)) = F j) (j : ℕ) :
    Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j) ((1 : WittExtendedSubring G.O) ⊗ₜ F (j + 1)) = (1 : WittExtendedSubring G.O) ⊗ₜ F j := by
  rw [Algebra.TensorProduct.map_tmul, hF]; rfl

variable {𝒯}

def eg (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (i : ℕ) (a a' : Fin (G.rk i)) (j : ℕ) :
    WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R :=
  ∑ β, (⟨e j i a a' β, (he.2 j).1 i a a' β⟩ : WittExtendedSubring G.O) ⊗ₜ (𝒯.D j).b β

def coeComplexPadicLinearMap : WittExtendedSubring G.O →ₗ[G.O] ℂ_[p] where
  toFun w := (w : ℂ_[p])
  map_add' _ _ := rfl
  map_smul' o w := by
    simp only [Algebra.smul_def, RingHom.id_apply]
    rfl

theorem coeComplexPadicLinearMap_injective : Function.Injective (coeComplexPadicLinearMap (G := G)) := fun _ _ h => Subtype.ext h

theorem tensorProduct_map_tr_eg_succ (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (i : ℕ) (a a' : Fin (G.rk i)) (j : ℕ) :
    Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j) (eg e he i a a' (j + 1)) = eg e he i a a' j := by
  have : Module.Free G.O (𝒯.D j).R := Module.Free.of_basis (𝒯.D j).b
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := (𝒯.D j).R) (coeComplexPadicLinearMap (G := G)) coeComplexPadicLinearMap_injective
  have hPt : (𝒯.D j).IsCoefficientAlgebraMap (RingHom.id ℂ_[p])
      (Algebra.TensorProduct.includeRight.toRingHom : (𝒯.D j).R →+* ℂ_[p] ⊗[G.O] (𝒯.D j).R) := by
    intro o
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, RingHom.id_apply,
      Algebra.TensorProduct.algebraMap_apply]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    rw [Algebra.smul_def, mul_one, Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  have h := congrFun (congrFun (congrFun (he.1 j (ℂ_[p] ⊗[G.O] (𝒯.D j).R) _ hPt) i) a) a'
  simp only [Lev.push, Matrix.of_apply] at h
  simp only [eg, map_sum, Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.id_apply]
  simpa [coeComplexPadicLinearMap, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

end lift

section lam
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} {𝒯 : Tower G}
  (H : Hida 𝒯)

def liftCompatibleFamily (F : ∀ j, (𝒯.D j).R) (hF : ∀ j, 𝒯.tr j (F (j + 1)) = F j) : H.Λ :=
  algebraMap 𝒯.Lim H.Λ (mkLim 𝒯 (fun j => (1 : WittExtendedSubring G.O) ⊗ₜ F j) (map_tr_one_tmul 𝒯 F hF))

theorem apply_liftCompatibleFamily_of_mem_pts (F : ∀ j, (𝒯.D j).R) (hF : ∀ j, 𝒯.tr j (F (j + 1)) = F j) {x : H.Λ →+* ℂ_[p]} (hx : x ∈ H.pts) :
    x (liftCompatibleFamily H F hF) = H.y x (F (H.j x)) := by
  obtain ⟨ev, hev, hx'⟩ := H.lies x hx
  rw [liftCompatibleFamily, hx']
  show ev ((1 : WittExtendedSubring G.O) ⊗ₜ F (H.j x)) = _
  rw [hev]
  simp

def liftE (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (i : ℕ) (a a' : Fin (G.rk i)) : H.Λ :=
  algebraMap 𝒯.Lim H.Λ (mkLim 𝒯 (eg e he i a a') (tensorProduct_map_tr_eg_succ e he i a a'))

theorem liftE_val (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (i : ℕ) (a a' : Fin (G.rk i))
    {x : H.Λ →+* ℂ_[p]} (hx : x ∈ H.pts) :
    x (liftE H e he i a a') = (𝒯.D (H.j x)).push (e (H.j x)) (H.y x) i a a' := by
  obtain ⟨ev, hev, hx'⟩ := H.lies x hx
  rw [liftE, hx']
  show ev (eg e he i a a' (H.j x)) = _
  simp only [eg, map_sum, hev, Lev.push, Matrix.of_apply, smul_eq_mul]

def liftM {m n : Type} (F : ∀ j, Matrix m n (𝒯.D j).R) (hF : ∀ j, (F (j + 1)).map (𝒯.tr j) = F j) : Matrix m n H.Λ :=
  Matrix.of fun a b => liftCompatibleFamily H (fun j => F j a b) (fun j => by
    have := congrFun (congrFun (hF j) a) b
    simpa using this)

theorem liftM_map {m n : Type} (F : ∀ j, Matrix m n (𝒯.D j).R) (hF : ∀ j, (F (j + 1)).map (𝒯.tr j) = F j)
    {x : H.Λ →+* ℂ_[p]} (hx : x ∈ H.pts) : (liftM H F hF).map x = (F (H.j x)).map (H.y x) := by
  ext a b
  simp only [liftM, Matrix.map_apply, Matrix.of_apply]
  exact apply_liftCompatibleFamily_of_mem_pts H _ _ hx

def liftScalarMatrix (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (i : ℕ) : Matrix (Fin (G.rk i)) (Fin (G.rk i)) H.Λ :=
  Matrix.of fun a a' => liftE H e he i a a'

theorem liftScalarMatrix_map (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) (he : 𝒯.Scalar e) (i : ℕ) {x : H.Λ →+* ℂ_[p]} (hx : x ∈ H.pts) :
    (liftScalarMatrix H e he i).map x = (𝒯.D (H.j x)).push (e (H.j x)) (H.y x) i := by
  ext a a'
  simp only [liftScalarMatrix, Matrix.map_apply, Matrix.of_apply]
  exact liftE_val H e he i a a' hx

theorem eq_of_pts {a b : H.Λ} (h : ∀ x ∈ H.pts, x a = x b) : a = b :=
  sub_eq_zero.mp (H.dense _ fun x hx => by rw [map_sub, h x hx, sub_self])

theorem mat_eq_of_pts {m n : Type} {P Q : Matrix m n H.Λ} (h : ∀ x ∈ H.pts, P.map x = Q.map x) : P = Q := by
  ext a b
  exact eq_of_pts H fun x hx => by simpa using congrFun (congrFun (h x hx) a) b

end lam
end ArtinGalois.GeneralizedEigenclassMatrices
