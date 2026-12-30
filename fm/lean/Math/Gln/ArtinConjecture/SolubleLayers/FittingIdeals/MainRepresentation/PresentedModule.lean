import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdealRelations
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

namespace ArtinSoluble.R

open TensorProduct LinearMap

variable {A G ι E E' : Type} [CommRing A] [Group G] [Preorder ι] [AddCommGroup E] [Module A E] [AddCommGroup E']
  [Module A E']

namespace Main

variable (A E) in
noncomputable def col (n : ℕ) : (Fin n → A) ⊗[A] E ≃ₗ[A] (Fin n → E) :=
  (TensorProduct.comm A _ E).trans (piScalarRight A A E (Fin n))

@[simp] theorem col_tmul {n : ℕ} (a : Fin n → A) (e : E) : col A E n (a ⊗ₜ e) = fun i => a i • e := by
  simp [col]

theorem col_rTensor {n m : ℕ} (f : (Fin n → A) →ₗ[A] Fin m → A) (x) :
    col A E m (f.rTensor E x) = mvec (toMatrix' f) (col A E n x) := by
  rw [← matVecLin_apply]
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a e =>
    ext i
    rw [rTensor_tmul, col_tmul, col_tmul, ← toMatrix'_mulVec]
    simp only [matVecLin_apply, mvec, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem rTensor_col_symm {n m : ℕ} (f : (Fin n → A) →ₗ[A] Fin m → A) (x) :
    f.rTensor E ((col A E n).symm x) = (col A E m).symm (mvec (toMatrix' f) x) := by
  rw [LinearEquiv.eq_symm_apply, col_rTensor, LinearEquiv.apply_symm_apply]

theorem col_symm {n : ℕ} (x : Fin n → E) : (col A E n).symm x = ∑ i, Pi.single i 1 ⊗ₜ x i := by
  rw [LinearEquiv.symm_apply_eq]; ext; simp [Pi.single_apply]

end Main

namespace Cplx.Matrix

open Main

variable {S : Cplx A G ι} {L : ι} (M : S.Matrix L)

abbrev dMat := toMatrix' M.d

abbrev gMat (g : G) := toMatrix' (M.g1 g)

abbrev rels {R : Type} [CommRing R] (φ : A →+* R) (η : G → R) := RelFitting.twistRels φ M.dMat M.gMat η

abbrev fittT {R : Type} [CommRing R] (φ : A →+* R) (η : G → R) : Ideal R := RelFitting.minorIdeal (M.rels φ η)

noncomputable def cyc (x : Fin M.n1 → E) : S.C1.obj L ⊗[A] E := M.a1.rTensor E ((col A E _).symm x)

theorem cyc_eq (x : Fin M.n1 → E) : M.cyc x = ∑ i, M.a1 (Pi.single i 1) ⊗ₜ x i := by
  simp [cyc, col_symm]

theorem lTensor_cyc (f : E →ₗ[A] E') (x : Fin M.n1 → E) : f.lTensor _ (M.cyc x) = M.cyc (f ∘ x) := by
  simp [cyc_eq]

variable {x : Fin M.n1 → E}

theorem d_comp (hx : mvec M.dMat x = 0) (f : E →ₗ[A] E') : mvec M.dMat (f ∘ x) = 0 := by
  ext i; simpa [mvec] using congr(f ($hx i))

theorem d1_cyc (hx : mvec M.dMat x = 0) : (S.d1.app L).rTensor E (M.cyc x) = 0 := by
  rw [cyc, ← rTensor_comp_apply, show S.d1.app L ∘ₗ M.a1 = M.a2 ∘ₗ M.d from LinearMap.ext M.comm,
    rTensor_comp_apply, rTensor_col_symm, hx, map_zero, map_zero]

theorem eq_zero_of_cyc (hx : mvec M.dMat x = 0) {y} (h : M.cyc x = (S.d0.app L).rTensor E y) : x = 0 := by
  simpa using (M.inj E _ y (by rw [rTensor_col_symm, hx, map_zero]) h).1

include M in
variable (E) in
theorem d0_injective : Function.Injective ((S.d0.app L).rTensor E) :=
  (injective_iff_map_eq_zero _).2 fun y hy => (M.inj E 0 y (map_zero _) (by rw [hy, map_zero])).2

theorem exists_cyc {z} (hz : (S.d1.app L).rTensor E z = 0) :
    ∃ x y, mvec M.dMat x = 0 ∧ z = M.cyc x + (S.d0.app L).rTensor E y := by
  obtain ⟨x, y, hx, e⟩ := M.surj E z hz
  exact ⟨col A E _ x, y, by rw [← col_rTensor, hx, map_zero], by simpa [cyc] using e⟩

theorem ρ_cyc (hx : mvec M.dMat x = 0) (g : G) :
    ∃ y, (S.C1.ρ L g).rTensor E (M.cyc x) = M.cyc (mvec (M.gMat g) x) + (S.d0.app L).rTensor E y := by
  obtain ⟨h1, h2, e⟩ := M.g_a1 g
  refine ⟨h1.rTensor E ((col A E _).symm x), ?_⟩
  rw [cyc, ← rTensor_comp_apply,
    show S.C1.ρ L g ∘ₗ M.a1 = M.a1 ∘ₗ M.g1 g + S.d0.app L ∘ₗ h1 + h2 ∘ₗ M.d from LinearMap.ext e]
  simp only [rTensor_add, LinearMap.add_apply, rTensor_comp_apply, rTensor_col_symm, hx, map_zero, add_zero, cyc]

end Cplx.Matrix

end ArtinSoluble.R
