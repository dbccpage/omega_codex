import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MinimalModelGaussianElimination
variable {A : Type} [CommRing A] {a b : ℕ → ℕ}

def hom2 (d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A) (hd : ∀ i, d (i + 1) * d i = 0)
    (d' : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b i)) A) (hd' : ∀ i, d' (i + 1) * d' i = 0)
    (u : ∀ i, Matrix (Fin (b i)) (Fin (a i)) A) (hu : ∀ i, d' i * u i = u (i + 1) * d i) :
    toCC a d hd ⟶ toCC b d' hd' :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (u i).mulVecLin)
    (fun i => by
      simp only [toCC, CochainComplex.of_d]
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hu i])

theorem hom2_f {d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A} {hd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b i)) A} {hd' : ∀ i, d' (i + 1) * d' i = 0}
    {u : ∀ i, Matrix (Fin (b i)) (Fin (a i)) A} {hu : ∀ i, d' i * u i = u (i + 1) * d i} (i : ℕ) :
    (hom2 d hd d' hd' u hu).f i = ModuleCat.ofHom (u i).mulVecLin := by
  rfl

theorem ofHom_mul {l m n : ℕ} (M : Matrix (Fin l) (Fin m) A) (N : Matrix (Fin m) (Fin n) A) :
    ModuleCat.ofHom N.mulVecLin ≫ ModuleCat.ofHom M.mulVecLin = ModuleCat.ofHom (M * N).mulVecLin := by
  rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul]

theorem ofHom_one (n : ℕ) :
    ModuleCat.ofHom (1 : Matrix (Fin n) (Fin n) A).mulVecLin = 𝟙 (ModuleCat.of A (Fin n → A)) := by
  rw [Matrix.mulVecLin_one]; rfl

theorem hom2_comp_one {d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A} {hd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b i)) A} {hd' : ∀ i, d' (i + 1) * d' i = 0}
    {u : ∀ i, Matrix (Fin (b i)) (Fin (a i)) A} {hu : ∀ i, d' i * u i = u (i + 1) * d i}
    {v : ∀ i, Matrix (Fin (a i)) (Fin (b i)) A} {hv : ∀ i, d i * v i = v (i + 1) * d' i}
    (h : ∀ i, v i * u i = 1) : hom2 d hd d' hd' u hu ≫ hom2 d' hd' d hd v hv = 𝟙 _ := by
  ext i : 1
  rw [HomologicalComplex.comp_f, hom2_f, hom2_f, HomologicalComplex.id_f]
  exact ((ofHom_mul (v i) (u i)).trans (by rw [h])).trans (ofHom_one _)

theorem hom2_comp_htpy {d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A} {hd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b i)) A} {hd' : ∀ i, d' (i + 1) * d' i = 0}
    {u : ∀ i, Matrix (Fin (b i)) (Fin (a i)) A} {hu : ∀ i, d' i * u i = u (i + 1) * d i}
    {v : ∀ i, Matrix (Fin (a i)) (Fin (b i)) A} {hv : ∀ i, d i * v i = v (i + 1) * d' i}
    (H : ∀ i, Matrix (Fin (a i)) (Fin (a (i + 1))) A) (h0 : v 0 * u 0 = 1 - H 0 * d 0)
    (hs : ∀ i, v (i + 1) * u (i + 1) = 1 - (d i * H i + H (i + 1) * d (i + 1))) :
    Nonempty (Homotopy (hom2 d hd d' hd' u hu ≫ hom2 d' hd' d hd v hv) (𝟙 _)) := by
  let h : ∀ i j, (ComplexShape.up ℕ).Rel j i → ((toCC a d hd).X i ⟶ (toCC a d hd).X j) := fun i j e =>
    eqToHom (by subst e; rfl) ≫ ModuleCat.ofHom (-(H j)).mulVecLin
  refine ⟨Homotopy.equivSubZero.symm ((Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' h))⟩
  ext1 i
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, hom2_f, hom2_f, HomologicalComplex.id_f]
  cases i with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
      (fun l hl => by simp at hl) h]
    ext x : 2
    simp [h, toCC]
    revert x; intro (x : Fin (a 0) → A)
    change v 0 *ᵥ (u 0 *ᵥ x) - x = -(H 0 *ᵥ (d 0 *ᵥ x))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  | succ i =>
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)
      (show (ComplexShape.up ℕ).Rel (i + 1) (i + 2) from rfl) h]
    ext x : 2
    simp [h, toCC]
    revert x; intro (x : Fin (a (i + 1)) → A)
    change v (i + 1) *ᵥ (u (i + 1) *ᵥ x) - x =
      -(H (i + 1) *ᵥ (d (i + 1) *ᵥ x)) + d i *ᵥ -(H i *ᵥ x)
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hs, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.add_mulVec]
    abel

end ArtinGaloisProofs.MinimalModelGaussianElimination
