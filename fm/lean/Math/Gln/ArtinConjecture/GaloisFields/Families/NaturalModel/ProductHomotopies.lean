import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Shapiro
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.NaturalModelBases

section pi
variable {R : Type} [CommRing R] {r : ℕ}

def piMap {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (f : ∀ i, K i ⟶ L i) :
    ArtinGalois.Fam.PiCochainComplex K ⟶ ArtinGalois.Fam.PiCochainComplex L where
  f q := ModuleCat.ofHom (LinearMap.pi fun i => ((f i).f q).hom ∘ₗ LinearMap.proj i)
  comm' p q _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    exact congrArg (fun g => (ModuleCat.Hom.hom g) (y i)) ((f i).comm p q)

theorem piMap_apply {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (f : ∀ i, K i ⟶ L i) (q : ℕ)
    (y : (ArtinGalois.Fam.PiCochainComplex K).X q) (i : Fin r) : ((piMap f).f q).hom y i = ((f i).f q).hom (y i) := rfl

theorem piMap_comp {K L M : Fin r → CochainComplex (ModuleCat R) ℕ} (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ M i) :
    piMap f ≫ piMap g = piMap (fun i => f i ≫ g i) :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem piMap_id (K : Fin r → CochainComplex (ModuleCat R) ℕ) : piMap (fun i => 𝟙 (K i)) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

def piHtpy {K L : Fin r → CochainComplex (ModuleCat R) ℕ} {f g : ∀ i, K i ⟶ L i} (h : ∀ i, Homotopy (f i) (g i)) :
    Homotopy (piMap f) (piMap g) where
  hom p q := ModuleCat.ofHom (LinearMap.pi fun i => ((h i).hom p q).hom ∘ₗ LinearMap.proj i)
  zero p q hpq := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    exact congrArg (fun t => (ModuleCat.Hom.hom t) (y i)) ((h i).zero p q hpq)
  comm q := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    exact congrArg (fun t => (ModuleCat.Hom.hom t) (y i)) ((h i).comm q)

def piHomotopyEquiv₂ {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (e : ∀ i, HomotopyEquiv (K i) (L i)) :
    HomotopyEquiv (ArtinGalois.Fam.PiCochainComplex K) (ArtinGalois.Fam.PiCochainComplex L) where
  hom := piMap fun i => (e i).hom
  inv := piMap fun i => (e i).inv
  homotopyHomInvId := (Homotopy.ofEq (piMap_comp _ _)).trans
    ((piHtpy fun i => (e i).homotopyHomInvId).trans (Homotopy.ofEq (piMap_id K)))
  homotopyInvHomId := (Homotopy.ofEq (piMap_comp _ _)).trans
    ((piHtpy fun i => (e i).homotopyInvHomId).trans (Homotopy.ofEq (piMap_id L)))

end pi

theorem bd_mulVec {R : Type} [CommRing R] {r : ℕ} {a b : Fin r → ℕ} (M : ∀ i, Matrix (Fin (a i)) (Fin (b i)) R)
    (w : (Σ i, Fin (b i)) → R) (i : Fin r) (j : Fin (a i)) :
    (blockDiagonal' M *ᵥ w) ⟨i, j⟩ = (M i *ᵥ fun j' => w ⟨i, j'⟩) j := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, blockDiagonal'_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ h
    simp [Ne.symm h]
  · simp

section blk
variable {A : Type} [CommRing A] {r : ℕ} (rk : Fin r → ℕ → ℕ)
  (dZ : ∀ i k, Matrix (Fin (rk i (k + 1))) (Fin (rk i k)) A) (hdd : ∀ i k, dZ i (k + 1) * dZ i k = 0)

def rkS (k : ℕ) : ℕ := ∑ i, rk i k

def sumIndexEquiv (k : ℕ) : (Σ i, Fin (rk i k)) ≃ Fin (rkS rk k) := finSigmaFinEquiv

def dS (k : ℕ) : Matrix (Fin (rkS rk (k + 1))) (Fin (rkS rk k)) A :=
  (blockDiagonal' fun i => dZ i k).submatrix (sumIndexEquiv rk (k + 1)).symm (sumIndexEquiv rk k).symm

include hdd in
theorem hdS (k : ℕ) : dS rk dZ (k + 1) * dS rk dZ k = 0 := by
  unfold dS
  rw [submatrix_mul_equiv, ← blockDiagonal'_mul]
  have h0 : (fun i => dZ i (k + 1) * dZ i k) = 0 := funext fun i => hdd i k
  rw [h0, blockDiagonal'_zero]
  ext a b
  rfl

theorem exists_rkS_eq_zero_of_lt (h : ∀ i, ∃ m0, ∀ k, m0 < k → rk i k = 0) : ∃ m0, ∀ k, m0 < k → rkS rk k = 0 := by
  choose m hm using h
  refine ⟨∑ i, m i, fun k hk => Finset.sum_eq_zero fun i _ => hm i k ?_⟩
  exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)) hk

variable {R : Type} [CommRing R] (φ : A →+* R)

def SumProductComponentEquiv (k : ℕ) : (Fin (rkS rk k) → R) ≃ₗ[R] (∀ i, Fin (rk i k) → R) :=
  (LinearEquiv.funCongrLeft R R (sumIndexEquiv rk k)).trans (LinearEquiv.piCurry R (fun i (_ : Fin (rk i k)) => R))

theorem LS_apply_index (k : ℕ) (v : Fin (rkS rk k) → R) (i : Fin r) (j : Fin (rk i k)) :
    SumProductComponentEquiv rk (R := R) k v i j = v (sumIndexEquiv rk k ⟨i, j⟩) := rfl

theorem LS_symm_apply_index (k : ℕ) (w : ∀ i, Fin (rk i k) → R) (m : Fin (rkS rk k)) :
    (SumProductComponentEquiv rk (R := R) k).symm w m = w ((sumIndexEquiv rk k).symm m).1 ((sumIndexEquiv rk k).symm m).2 := rfl

theorem dS_map_mulVec_apply (k : ℕ) (v : Fin (rkS rk k) → R) (i : Fin r) (j : Fin (rk i (k + 1))) :
    ((dS rk dZ k).map φ *ᵥ v) (sumIndexEquiv rk (k + 1) ⟨i, j⟩) = ((dZ i k).map φ *ᵥ fun j' => v (sumIndexEquiv rk k ⟨i, j'⟩)) j := by
  rw [dS, ← Matrix.submatrix_map, submatrix_mulVec_equiv, Function.comp_apply, Equiv.symm_apply_apply,
    blockDiagonal'_map _ _ (map_zero φ), bd_mulVec]
  rfl

def sumMatrixComplexIsoPi : ArtinGalois.Fam.BaseChangedMatrixComplex (dS rk dZ) (hdS rk dZ hdd) φ ≅ ArtinGalois.Fam.PiCochainComplex (fun i => ArtinGalois.Fam.BaseChangedMatrixComplex (dZ i) (hdd i) φ) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (SumProductComponentEquiv rk (R := R) k).toModuleIso) (by
    rintro i j (rfl : i + 1 = j)
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i' => funext fun j' => ?_)
    change ((ArtinGalois.Fam.BaseChangedMatrixComplex (dZ i') (hdd i') φ).d i (i + 1)).hom (SumProductComponentEquiv rk i v i') j' =
      SumProductComponentEquiv rk (i + 1) (((ArtinGalois.Fam.BaseChangedMatrixComplex (dS rk dZ) (hdS rk dZ hdd) φ).d i (i + 1)).hom v) i' j'
    simp only [ArtinGalois.Fam.BaseChangedMatrixComplex, ArtinGalois.Fam.toCC, CochainComplex.of_d, ModuleCat.hom_ofHom, Matrix.mulVecLin_apply]
    exact (dS_map_mulVec_apply rk dZ φ i v i' j').symm)

end blk
end ArtinGaloisProofs.NaturalModelBases
