import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FreeResolution
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Matrix
noncomputable section
namespace ArtinGaloisProofs.MatrixComplexDirectSum

section gen
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

theorem isIso_map_desc (F : C ⥤ D) [F.Additive] {r : ℕ} (K Z : Fin r → C) [HasBiproduct K] (S : C)
    (ι : ∀ j, Z j ⟶ S) (π : ∀ j, S ⟶ Z j) (h1 : ∀ j, ι j ≫ π j = 𝟙 _)
    (h2 : ∀ j k, j ≠ k → ι j ≫ π k = 0) (h3 : ∑ j, π j ≫ ι j = 𝟙 S)
    (G : ∀ j, K j ⟶ Z j) (hG : ∀ j, IsIso (F.map (G j))) :
    IsIso (F.map (biproduct.desc fun j => G j ≫ ι j)) := by
  refine ⟨∑ j, F.map (π j) ≫ inv (F.map (G j)) ≫ F.map (biproduct.ι K j), ?_, ?_⟩
  · rw [biproduct.desc_eq, F.map_sum, Preadditive.sum_comp]
    calc ∑ j, F.map (biproduct.π K j ≫ G j ≫ ι j) ≫
          (∑ k, F.map (π k) ≫ inv (F.map (G k)) ≫ F.map (biproduct.ι K k))
        = ∑ j, F.map (biproduct.π K j ≫ biproduct.ι K j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Preadditive.comp_sum, Finset.sum_eq_single j]
          · simp only [F.map_comp, Category.assoc]
            rw [← F.map_comp_assoc (ι j), h1, F.map_id, Category.id_comp, IsIso.hom_inv_id_assoc]
          · intro k _ hk
            simp only [F.map_comp, Category.assoc]
            rw [← F.map_comp_assoc (ι j), h2 j k (Ne.symm hk), F.map_zero]
            simp
          · simp
      _ = _ := by rw [← F.map_sum, biproduct.total, F.map_id]
  · rw [Preadditive.sum_comp]
    calc ∑ j, (F.map (π j) ≫ inv (F.map (G j)) ≫ F.map (biproduct.ι K j)) ≫
          F.map (biproduct.desc fun j => G j ≫ ι j)
        = ∑ j, F.map (π j ≫ ι j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Category.assoc, ← F.map_comp, biproduct.ι_desc]
          simp only [F.map_comp, IsIso.inv_hom_id_assoc]
      _ = _ := by rw [← F.map_sum, h3, F.map_id]

end gen

variable {R : Type} [CommRing R] {r : ℕ} {rk : Fin r → ℕ → ℕ}

def rkS (rk : Fin r → ℕ → ℕ) (i : ℕ) : ℕ := ∑ j, rk j i

def eS (rk : Fin r → ℕ → ℕ) (i : ℕ) : (Σ j, Fin (rk j i)) ≃ Fin (rkS rk i) := finSigmaFinEquiv

def dS {A : Type} [CommRing A] (d : ∀ j i, Matrix (Fin (rk j (i + 1))) (Fin (rk j i)) A) (i : ℕ) :
    Matrix (Fin (rkS rk (i + 1))) (Fin (rkS rk i)) A :=
  (blockDiagonal' fun j => d j i).submatrix (eS rk (i + 1)).symm (eS rk i).symm

theorem dS_mul_dS_eq_zero {A : Type} [CommRing A] (d : ∀ j i, Matrix (Fin (rk j (i + 1))) (Fin (rk j i)) A)
    (hd : ∀ j i, d j (i + 1) * d j i = 0) (i : ℕ) : dS d (i + 1) * dS d i = 0 := by
  rw [dS, dS, submatrix_mul_equiv, ← blockDiagonal'_mul]
  simp only [hd]
  ext a b
  simp [blockDiagonal'_apply]

theorem directSumDifferential_map {A : Type} [CommRing A] (d : ∀ j i, Matrix (Fin (rk j (i + 1))) (Fin (rk j i)) A)
    (φ : A →+* R) (i : ℕ) : (dS d i).map φ = dS (fun j i => (d j i).map φ) i := by
  rw [dS, dS, ← submatrix_map, blockDiagonal'_map _ _ (map_zero φ)]

def prL (rk : Fin r → ℕ → ℕ) (j : Fin r) (i : ℕ) : (Fin (rkS rk i) → R) →ₗ[R] (Fin (rk j i) → R) :=
  LinearMap.funLeft R R fun a => eS rk i ⟨j, a⟩

def inL (rk : Fin r → ℕ → ℕ) (j : Fin r) (i : ℕ) : (Fin (rk j i) → R) →ₗ[R] (Fin (rkS rk i) → R) :=
  LinearMap.funLeft R R (eS rk i).symm ∘ₗ (LinearEquiv.piCurry R fun _ _ => R).symm.toLinearMap ∘ₗ
    LinearMap.single R (fun k => Fin (rk k i) → R) j

theorem prL_inL (j k : Fin r) (i : ℕ) (v : Fin (rk j i) → R) :
    prL rk k i (inL rk j i v) = (Pi.single j v : ∀ l, Fin (rk l i) → R) k := by
  funext a
  exact congrArg (fun s : Σ l, Fin (rk l i) => (Pi.single j v : ∀ l, Fin (rk l i) → R) s.1 s.2)
    ((eS rk i).symm_apply_apply ⟨k, a⟩)

theorem prL_ext {i : ℕ} {x y : Fin (rkS rk i) → R} (h : ∀ k, prL rk k i x = prL rk k i y) : x = y := by
  funext b
  obtain ⟨⟨k, a⟩, rfl⟩ := (eS rk i).surjective b
  exact congrFun (h k) a

variable (d : ∀ j i, Matrix (Fin (rk j (i + 1))) (Fin (rk j i)) R)

theorem prL_dS_mulVec (j : Fin r) (i : ℕ) (x : Fin (rkS rk i) → R) :
    prL rk j (i + 1) (dS d i *ᵥ x) = d j i *ᵥ prL rk j i x := by
  funext a
  simp only [prL, LinearMap.funLeft_apply, mulVec, dotProduct, dS, submatrix_apply, Equiv.symm_apply_apply]
  rw [← (eS rk i).sum_comp, Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single j]
  · simp [blockDiagonal'_apply_eq]
  · intro k _ hk
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
  · simp

theorem dS_mulVec_inL (j : Fin r) (i : ℕ) (v : Fin (rk j i) → R) :
    dS d i *ᵥ inL rk j i v = inL rk j (i + 1) (d j i *ᵥ v) := by
  refine prL_ext fun k => ?_
  rw [prL_dS_mulVec, prL_inL, prL_inL]
  rcases eq_or_ne k j with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

variable (hd : ∀ j i, d j (i + 1) * d j i = 0) (hS : ∀ i, dS d (i + 1) * dS d i = 0)

def inC (j : Fin r) : ArtinGalois.Fam.toCC (rk j) (d j) (hd j) ⟶ ArtinGalois.Fam.toCC (rkS rk) (dS d) hS :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (inL rk j i)) fun i => by
    simp only [ArtinGalois.Fam.toCC, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    exact dS_mulVec_inL d j i v

def prC (j : Fin r) : ArtinGalois.Fam.toCC (rkS rk) (dS d) hS ⟶ ArtinGalois.Fam.toCC (rk j) (d j) (hd j) :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (prL rk j i)) fun i => by
    simp only [ArtinGalois.Fam.toCC, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    exact (prL_dS_mulVec d j i v).symm

theorem inC_comp_prC (j : Fin r) : inC d hd hS j ≫ prC d hd hS j = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (prL_inL j j i v).trans (Pi.single_eq_same (M := fun l => Fin (rk l i) → R) j v)

theorem inC_comp_prC_of_ne {j k : Fin r} (h : j ≠ k) : inC d hd hS j ≫ prC d hd hS k = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (prL_inL j k i v).trans (Pi.single_eq_of_ne (M := fun l => Fin (rk l i) → R) (Ne.symm h) v)

theorem total : ∑ j, prC d hd hS j ≫ inC d hd hS j = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  change (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) i).map
    (∑ j, prC d hd hS j ≫ inC d hd hS j) = _
  rw [Functor.map_sum]
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_sum]
  refine LinearMap.ext fun x => ?_
  refine (LinearMap.sum_apply ..).trans ?_
  change ∑ j, inL rk j i (prL rk j i x) = x
  refine prL_ext fun k => ?_
  simp only [map_sum, prL_inL]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem exists_toCC_bijective_homologyMap {rk : ℕ → ℕ} {a b : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} (h : a = b)
    (ha : ∀ i, a (i + 1) * a i = 0) (hb : ∀ i, b (i + 1) * b i = 0) {X : CochainComplex (ModuleCat R) ℕ}
    (H : ∃ G : X ⟶ ArtinGalois.Fam.toCC rk b hb, ∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) :
    ∃ G : X ⟶ ArtinGalois.Fam.toCC rk a ha, ∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom := by
  subst h; exact H

theorem exists_sum (K : Fin r → CochainComplex (ModuleCat R) ℕ)
    (G : ∀ j, K j ⟶ ArtinGalois.Fam.toCC (rk j) (d j) (hd j))
    (hG : ∀ j i, Function.Bijective (HomologicalComplex.homologyMap (G j) i).hom) :
    ∃ G' : (∐ K) ⟶ ArtinGalois.Fam.toCC (rkS rk) (dS d) hS,
      ∀ i, Function.Bijective (HomologicalComplex.homologyMap G' i).hom := by
  have : HasFiniteBiproducts (CochainComplex (ModuleCat R) ℕ) := HasFiniteBiproducts.of_hasFiniteCoproducts
  refine ⟨(biproduct.isoCoproduct K).inv ≫ biproduct.desc (fun j => G j ≫ inC d hd hS j), fun i => ?_⟩
  let F := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) i
  change Function.Bijective (F.map _).hom
  have := isIso_map_desc F K _ _ (inC d hd hS) (prC d hd hS) (inC_comp_prC d hd hS)
    (fun j k h => inC_comp_prC_of_ne d hd hS h) (total d hd hS) G
    (fun j => (ConcreteCategory.isIso_iff_bijective _).2 (hG j i))
  rw [F.map_comp]
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

end ArtinGaloisProofs.MatrixComplexDirectSum

open ArtinGaloisProofs.MatrixComplexDirectSum in
theorem ArtinGalois.Fam.fMNatSum_holds : ArtinGalois.Fam.NaturalModelDirectSum := by
  unfold ArtinGalois.Fam.NaturalModelDirectSum
  intro A _ r rk dZ hdd hb
  refine ⟨rkS rk, dS dZ, dS_mul_dS_eq_zero dZ hdd, ?_, ?_⟩
  · choose m hm using hb
    refine ⟨Finset.univ.sup m, fun i hi => Finset.sum_eq_zero fun j _ => hm j i ?_⟩
    exact lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hi
  · intro R _ φ K G hG
    have h : (fun i => (dS dZ i).map φ) = dS (fun j i => (dZ j i).map φ) := funext (directSumDifferential_map dZ φ)
    exact exists_toCC_bijective_homologyMap h _ _ (exists_sum (fun j i => (dZ j i).map φ)
      (fun j i => by rw [← Matrix.map_mul, hdd j i, Matrix.map_zero _ (map_zero φ)])
      (fun i => by simp only [← directSumDifferential_map]; rw [← Matrix.map_mul, dS_mul_dS_eq_zero dZ hdd i, Matrix.map_zero _ (map_zero φ)]) K G hG)
