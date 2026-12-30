import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech

variable {S a b c a' b' c' : Type} [CommRing S] [Fintype a] [Fintype b] [Fintype c] [Fintype a'] [Fintype b'] [Fintype c']
  {v : S} {f : Fin 5 → S}

structure ThreeTermMatrixComplex (v : S) (a b c : Type) [Fintype a] [Fintype b] where
  D0 : Matrix b a S
  D1 : Matrix c b S
  dd : ∀ {M : Type} [AddCommGroup M] [Module S M], (∀ x : M, v • x = 0) → ∀ x : a → M, mvec D1 (mvec D0 x) = 0

structure ThreeTermMatrixComplex.Hom (P : ThreeTermMatrixComplex v a b c) (P' : ThreeTermMatrixComplex v a' b' c') where
  φ0 : Matrix a' a S
  φ1 : Matrix b' b S
  φ2 : Matrix c' c S
  comm0 : ∀ {M : Type} [AddCommGroup M] [Module S M], (∀ x : M, v • x = 0) → ∀ x : a → M,
    mvec P'.D0 (mvec φ0 x) = mvec φ1 (mvec P.D0 x)
  comm1 : ∀ {M : Type} [AddCommGroup M] [Module S M], (∀ x : M, v • x = 0) → ∀ x : b → M,
    mvec P'.D1 (mvec φ1 x) = mvec φ2 (mvec P.D1 x)

variable (S) in
def supp (Θ : c → Prop) (M : Type) [AddCommGroup M] [Module S M] : Submodule S (c → M) where
  carrier := {y | ∀ k, ¬ Θ k → y k = 0}
  zero_mem' _ _ := rfl
  add_mem' a b k h := by simp [a k h, b k h]
  smul_mem' r _ a k h := by simp [a k h]

def ThreeTermMatrixComplex.pre (P : ThreeTermMatrixComplex v a b c) (Θ : c → Prop) (M : Type) [AddCommGroup M] [Module S M] : Submodule S (b → M) :=
  (supp S Θ M).comap (matVecLin M P.D1)

abbrev OnFace (v : S) (f : Fin 5 → S) (I : Face) : Type := LocalizedModule (mon f I) (S ⧸ Ideal.span {v})

theorem onFace_kill (v : S) (f : Fin 5 → S) (I : Face) (x : OnFace v f I) : v • x = 0 := by
  simpa using (Glue.Loc.lives (R := S) (S := S) (f := f) (I := I) (Glue.kill_bar (S := S) (u := v))).kill x

structure Cmp (f : Fin 5 → S) (P : ThreeTermMatrixComplex v a b c) (Θ : Face → c → Prop) (X : Cube S Face) where
  mono : ∀ {I J}, I ≤ J → ∀ k, Θ I k → Θ J k
  c1 : ∀ I, P.pre (Θ I) (OnFace v f I) →ₗ[S] (X.obj I).X 1
  c2 : ∀ I, supp S (Θ I) (OnFace v f I) →ₗ[S] (X.obj I).X 2
  triv : ∀ I n, n ≠ 1 → n ≠ 2 → Subsingleton ((X.obj I).X n)
  comm : ∀ I x, (X.obj I).d 1 (c1 I x) = c2 I ⟨mvec P.D1 x.1, x.2⟩
  res1 : ∀ {I J} (h : I ≤ J) (x : P.pre (Θ I) (OnFace v f I)) (x' : P.pre (Θ J) (OnFace v f J)),
    (∀ k, x'.1 k = locRes _ f h (x.1 k)) → (X.res h).f 1 (c1 I x) = c1 J x'
  res2 : ∀ {I J} (h : I ≤ J) (x : supp S (Θ I) (OnFace v f I)) (x' : supp S (Θ J) (OnFace v f J)),
    (∀ k, x'.1 k = locRes _ f h (x.1 k)) → (X.res h).f 2 (c2 I x) = c2 J x'
  inj : ∀ I (x : a → OnFace v f I), mvec P.D0 x = 0 → x = 0
  ker : ∀ I x, c1 I x = 0 ↔ ∃ y, mvec P.D0 y = x.1
  surj1 : ∀ I, Surjective (c1 I)
  bij2 : ∀ I, Bijective (c2 I)
  onto : ∀ I (y : c → OnFace v f I), ∃ x, ∀ k, ¬ Θ I k → mvec P.D1 x k = y k

structure Cmp.Over {P : ThreeTermMatrixComplex v a b c} {P' : ThreeTermMatrixComplex v a' b' c'} {Θ Θ'} {X X' : Cube S Face} (C : Cmp f P Θ X) (C' : Cmp f P' Θ' X')
    (φ : P.Hom P') (ψ : Map X X') : Prop where
  e1 : ∀ I x, ∃ x', C'.c1 I x' = (ψ.app I).f 1 (C.c1 I x) ∧ x'.1 = mvec φ.φ1 x.1
  e2 : ∀ I x, ∃ x', C'.c2 I x' = (ψ.app I).f 2 (C.c2 I x) ∧ x'.1 = mvec φ.φ2 x.1

end ArtinSoluble.R.ModelComparison₂
