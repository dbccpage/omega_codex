import Mathlib

namespace ArtinSoluble.Charts
open Matrix

variable {ι κ R : Type} [CommRing R]

def sel [DecidableEq ι] (J : Finset ι) (i : ι) : ι ⊕ ι := if i ∈ J then .inr i else .inl i

def complementCoordinate [DecidableEq ι] (J : Finset ι) (i : ι) : ι ⊕ ι := if i ∈ J then .inl i else .inr i

def pminor [DecidableEq ι] (A : Matrix ι ι R) (J : Finset ι) : R :=
  (A.submatrix (Subtype.val : J → ι) Subtype.val).det

def IsSkew (c : ι → ι) (G : Matrix ι ι R) : Prop := ∀ z w, G (c w) (c z) = -G z w

def frame [DecidableEq ι] (J : Finset ι) (A : Matrix ι ι R) : Matrix (ι ⊕ ι) ι R :=
  Matrix.of fun k j => Sum.elim (fun i => if i ∈ J then A i j else (1 : Matrix ι ι R) i j)
    (fun i => if i ∈ J then (1 : Matrix ι ι R) i j else A i j) k

def graph [Fintype ι] [DecidableEq ι] (J : Finset ι) (A : Matrix ι ι R) :
    Submodule R (ι ⊕ ι → R) where
  carrier := {v | v ∘ complementCoordinate J = A *ᵥ (v ∘ sel J)}
  add_mem' {a b} ha hb := by
    change a ∘ complementCoordinate J + b ∘ complementCoordinate J = A *ᵥ (a ∘ sel J + b ∘ sel J)
    rw [mulVec_add]; exact congrArg₂ _ ha hb
  zero_mem' := (mulVec_zero A).symm
  smul_mem' r a ha := by
    change r • (a ∘ complementCoordinate J) = A *ᵥ (r • (a ∘ sel J))
    rw [mulVec_smul]; exact congrArg _ ha

def colSpan [Fintype ι] (M : Matrix κ ι R) : Submodule R (κ → R) := LinearMap.range M.mulVecLin

def pluckerVector₂ [Fintype ι] [DecidableEq ι] (M : Matrix κ ι R) (a : ι → κ) : R := (M.submatrix a id).det

def cols [DecidableEq ι] (w : (ι → κ) → R) (a : ι → κ) : Matrix κ ι R :=
  Matrix.of fun k j => w (Function.update a j k)

def space [Fintype ι] [DecidableEq ι] (w : (ι → κ) → R) : Submodule R (κ → R) :=
  ⨆ a, colSpan (cols w a)

noncomputable def chart [DecidableEq ι] (w : (ι → ι ⊕ ι) → R) (J : Finset ι) : Matrix ι ι R :=
  Ring.inverse (w (sel J)) • (cols w (sel J)).submatrix (complementCoordinate J) id

structure IsPluckerVector [Fintype ι] [DecidableEq ι] (w : (ι → κ) → R) : Prop where
  alt : ∀ a i j, i ≠ j → w (Function.update a j (a i)) = 0
  rel : ∀ a b, w a * pluckerVector₂ (cols w a) b = w a ^ Fintype.card ι * w b

def form [Fintype ι] (c : ι → ι) (v v' : ι ⊕ ι → R) : R :=
  ∑ i, (v (.inl i) * v' (.inr (c i)) + v (.inr (c i)) * v' (.inl i))

structure IsLagrangianPlucker [Fintype ι] [DecidableEq ι] (c : ι → ι) (w : (ι → ι ⊕ ι) → R) : Prop where
  isPlucker : IsPluckerVector w
  invol : Function.Involutive c
  iso : ∀ a i j, form c (fun k => cols w a k i) (fun k => cols w a k j) = 0
  inv : ∀ i, ∃ g : Equiv.Perm ι, g i = c i ∧ ∀ a, w (Sum.map g g ∘ a ∘ g.symm) = w a

def specialize {A 𝔬 O : Type} [CommRing A] [CommRing 𝔬] [CommRing O] (e : A →+* 𝔬) (π : A →+* O)
    (𝓖 : Submodule 𝔬 (κ → 𝔬)) : Submodule O (κ → O) :=
  Submodule.span O {x | ∃ v : κ → A, e ∘ v ∈ 𝓖 ∧ π ∘ v = x}

end ArtinSoluble.Charts
