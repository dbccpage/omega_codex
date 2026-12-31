import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.FreeOverLocalRing
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.CommutingIdempotentAlgebra
variable {R : Type} [CommRing R]

section img
variable (C : CochainComplex (ModuleCat.{0} R) ℕ) (E : C ⟶ C)

def rg (i : ℕ) : Submodule R (C.X i) := LinearMap.range (E.f i).hom

theorem comm_app (i : ℕ) (x : C.X i) :
    (C.d i (i + 1)).hom ((E.f i).hom x) = (E.f (i + 1)).hom ((C.d i (i + 1)).hom x) := by
  have h := congrArg (fun u => u.hom x) (E.comm i (i + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

def imageDifferential (i : ℕ) : rg C E i →ₗ[R] rg C E (i + 1) :=
  (C.d i (i + 1)).hom.restrict (fun v hv => by
    obtain ⟨w, rfl⟩ := hv
    exact ⟨(C.d i (i + 1)).hom w, (comm_app C E i w).symm⟩)

def imC : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of R (rg C E i)) (fun i => ModuleCat.ofHom (imageDifferential C E i)) (fun i => by
    ext x
    have h := congrArg (fun u => u.hom (x : C.X i)) (C.d_comp_d i (i + 1) (i + 1 + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h)

def ιI : imC C E ⟶ C where
  f i := ModuleCat.ofHom (rg C E i).subtype
  comm' := by
    rintro i j (rfl : i + 1 = j)
    ext x
    simp only [imC, CochainComplex.of_d]
    rfl

def πI : C ⟶ imC C E where
  f i := ModuleCat.ofHom (E.f i).hom.rangeRestrict
  comm' := by
    rintro i j (rfl : i + 1 = j)
    ext x
    simp only [imC, CochainComplex.of_d]
    apply Subtype.ext
    exact comm_app C E i x

theorem ιπ (hE : E ≫ E = E) : ιI C E ≫ πI C E = 𝟙 _ := by
  ext i x
  apply Subtype.ext
  obtain ⟨v, y, rfl⟩ := x
  have h := congrArg (fun u => (u.f i).hom y) hE
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

theorem πι : πI C E ≫ ιI C E = E := by
  ext i x
  rfl

end img

theorem split_mat (hA : Nontrivial R → IsLocalRing R) (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (hP : ∀ i, Module.Projective R (C.X i)) (hF : ∀ i, Module.Finite R (C.X i)) (m : ℕ)
    (hm : ∀ i, m < i → Subsingleton (C.X i)) (E : C ⟶ C) (hE : E ≫ E = E) :
    ∃ (r : ℕ → ℕ) (d' : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R) (dd' : ∀ i, d' (i + 1) * d' i = 0)
      (_ : ∃ m, ∀ i, m < i → r i = 0) (f : toCC r d' dd' ⟶ C) (g : C ⟶ toCC r d' dd'), f ≫ g = 𝟙 _ ∧ g ≫ f = E := by
  have hX : ∀ i, ∃ r : ℕ, Nonempty (rg C E i ≃ₗ[R] (Fin r → R)) ∧ (Subsingleton (rg C E i) → r = 0) := fun i => by
    have hsplit : (E.f i).hom.rangeRestrict ∘ₗ (rg C E i).subtype = LinearMap.id := by
      ext ⟨x, y, rfl⟩
      have h := congrArg (fun u => (u.f i).hom y) hE
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
      show (E.f i).hom ((E.f i).hom y) = (E.f i).hom y
      exact h
    have := hP i
    have := hF i
    have : Module.Projective R (rg C E i) := Module.Projective.of_split _ _ hsplit
    have : Module.Finite R (rg C E i) :=
      Module.Finite.of_surjective (E.f i).hom.rangeRestrict (LinearMap.surjective_rangeRestrict _)
    exact ArtinGaloisProofs.FiniteModelFreeOverLocalRing.exists_equiv hA
  choose r e hr using hX
  obtain ⟨d', dd', ⟨J⟩⟩ := ArtinGaloisProofs.FiniteModelFreeOverLocalRing.toMat (imC C E) r fun i => (e i).some
  refine ⟨r, d', dd', ⟨m, fun i hi => hr i (by have := hm i hi; infer_instance)⟩, J.hom ≫ ιI C E, πI C E ≫ J.inv, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (ιI C E), ιπ C E hE, Category.id_comp, J.hom_inv_id]
  · rw [Category.assoc, ← Category.assoc J.inv, J.inv_hom_id, Category.id_comp, πι]

theorem toCCHom_of {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
    (φ : toCC rk d dd ⟶ toCC rk d dd) :
    ∃ (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (ht : IsChain d t), toCCHom rk d dd t ht = φ := by
  let L : ∀ i, (Fin (rk i) → R) →ₗ[R] (Fin (rk i) → R) := fun i => (φ.f i).hom
  refine ⟨fun i => LinearMap.toMatrix' (L i), fun i => ?_, ?_⟩
  · apply Matrix.toLin'.injective
    show Matrix.toLin' (d i * LinearMap.toMatrix' (L i)) = Matrix.toLin' (LinearMap.toMatrix' (L (i + 1)) * d i)
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun v => ?_
    have h := congrArg (fun u => u.hom v) (φ.comm i (i + 1))
    simp only [toCC, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom] at h
    exact h
  · ext i x
    exact LinearMap.congr_fun (Matrix.toLin'_toMatrix' (L i)) x

end ArtinGaloisProofs.CommutingIdempotentAlgebra
