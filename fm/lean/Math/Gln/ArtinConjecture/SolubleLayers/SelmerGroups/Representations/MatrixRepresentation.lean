import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdeal

open Matrix

namespace ArtinSoluble

section mvec

variable {R M m n : Type} [Ring R] [AddCommGroup M] [Module R M] [Fintype n]

def mvec (D : Matrix m n R) (x : n → M) : m → M := fun i => ∑ j, D i j • x j

theorem matVec_mul {k : Type} [Fintype k] (D : Matrix m n R) (E : Matrix n k R) (x : k → M) :
    mvec (D * E) x = mvec D (mvec E x) := by
  ext i
  simp only [mvec, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

@[simp] theorem matVec_one [DecidableEq n] (x : n → M) : mvec (1 : Matrix n n R) x = x := by
  ext i; simp [mvec, Matrix.one_apply]

@[simp] theorem matVec_eq_mulVec (D : Matrix m n R) (x : n → R) : mvec D x = D *ᵥ x := rfl

variable (M) in
def matVecLin {R : Type} [CommRing R] [Module R M] (D : Matrix m n R) : (n → M) →ₗ[R] m → M where
  toFun := mvec D
  map_add' x y := by ext i; simp [mvec, Finset.sum_add_distrib]
  map_smul' r x := by ext i; simp [mvec, Finset.smul_sum, smul_comm r]

@[simp] theorem matVecLin_apply {R : Type} [CommRing R] [Module R M] (D : Matrix m n R) (x : n → M) :
    matVecLin M D x = mvec D x := rfl

end mvec

abbrev Families (A R I ι : Type) [CommRing A] [CommRing R] [Algebra A R] : Type 1 :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M], Submodule R (I → ι → M)

def Presents {A R I ι m n : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype n] (F : Families A R I ι)
    (D : Matrix m n R) (u : I → Matrix ι n R) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M],
    Set.BijOn (fun (x : n → M) t => mvec (u t) x) {x | mvec D x = 0} (F M)

abbrev MatRep (G ι R : Type) [Group G] [Fintype ι] [DecidableEq ι] [CommRing R] : Type := G →* Matrix ι ι R

namespace MatRep

variable (A : Type) {G H ι R R' Ω : Type} [Group G] [Group H] [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing R]
  [CommRing R'] [Algebra A R] (ρ : MatRep G ι R)

def map (f : R →+* R') : MatRep G ι R' := f.mapMatrix.toMonoidHom.comp ρ

abbrev base (R' : Type) [CommRing R'] [Algebra R R'] : MatRep G ι R' := ρ.map (algebraMap R R')

def pull (f : H →* G) : MatRep H ι R := MonoidHom.comp ρ f

def twist (χ : G →* Rˣ) : MatRep G ι R where
  toFun g := (χ g : R) • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

def dual : MatRep G ι R where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp

def ofChar (χ : G →* Rˣ) : MatRep G Unit R := twist 1 χ

@[simp] theorem map_apply (f : R →+* R') (g : G) : ρ.map f g = (ρ g).map f := rfl
@[simp] theorem pull_apply (f : H →* G) (g : H) : ρ.pull f g = ρ (f g) := rfl
@[simp] theorem twist_apply (χ : G →* Rˣ) (g : G) : ρ.twist χ g = (χ g : R) • ρ g := rfl
@[simp] theorem dual_apply (g : G) : ρ.dual g = (ρ g⁻¹)ᵀ := rfl
@[simp] theorem ofChar_apply (χ : G →* Rˣ) (g : G) (i j : Unit) : ofChar χ g i j = χ g := by simp [ofChar]

def tensor (M : Type) [AddCommGroup M] [Module R M] : Representation R G (ι → M) where
  toFun g := matVecLin M (ρ g)
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by simp [matVec_mul]

abbrev lin : Representation R G (ι → R) := ρ.tensor R

@[simp] theorem tensor_apply {M : Type} [AddCommGroup M] [Module R M] (g : G) (x : ι → M) :
    ρ.tensor M g x = mvec (ρ g) x := rfl

theorem lin_apply (g : G) (x : ι → R) : ρ.lin g x = ρ g *ᵥ x := rfl

variable [TopologicalSpace G] [MulAction G Ω]

def Cont : Prop := ∀ i j, IsCont A fun g => ρ g i j

abbrev cocycleFam (J : Set G) : Families A R G ι := fun M _ _ _ _ => contCocycles A (ρ.tensor M) J

abbrev symbolFam (J : Set G) (Z : Set Ω) : Families A R (Ω × Ω) ι := fun M _ _ _ _ => symbols A (ρ.tensor M) J Z

noncomputable def symbolIdeal (J : Set G) (Z : Set Ω) : Ideal R :=
  sInf {I | ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Module A M) (_ : IsScalarTower A R M),
    ∃ b ∈ ρ.symbolFam A J Z M, Submodule.span R {m | ∃ t i, b t i = m} = ⊤ ∧ fitt R M = I}

end MatRep

end ArtinSoluble
