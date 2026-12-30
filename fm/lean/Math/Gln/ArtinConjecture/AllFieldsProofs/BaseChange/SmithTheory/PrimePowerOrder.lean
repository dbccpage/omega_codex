import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {κ : Type} [Field κ]
open ArtinAllFields.Tr

namespace InductAux

theorem aut_pow_succ_app {X : Space κˣ} (g : Aut X) (n : ℕ) (m : SimplexCategoryᵒᵖ) (x : X.V.obj m) :
    (g ^ (n + 1)).hom.hom.app m x = (g ^ n).hom.hom.app m (g.hom.hom.app m x) := by
  rw [pow_succ, Aut.Aut_mul_def]; rfl

theorem aut_inv_hom_app {X : Space κˣ} (g : Aut X) (m : SimplexCategoryᵒᵖ) (x : X.V.obj m) :
    g.inv.hom.app m (g.hom.hom.app m x) = x := by
  have := congrArg (fun u : X ⟶ X => u.hom.app m x) g.hom_inv_id
  exact this

theorem aut_hom_inv_app {X : Space κˣ} (g : Aut X) (m : SimplexCategoryᵒᵖ) (x : X.V.obj m) :
    g.hom.hom.app m (g.inv.hom.app m x) = x := by
  have := congrArg (fun u : X ⟶ X => u.hom.app m x) g.inv_hom_id
  exact this

theorem fixMap_app {X : Space κˣ} {h g : Aut X} (hc : Commute h g) (m : SimplexCategoryᵒᵖ) (x : (fix h).V.obj m) :
    ((fixMap hc).hom.app m x).1 = g.hom.hom.app m x.1 := rfl

def restr {X : Space κˣ} {h g : Aut X} (hc : Commute h g) : Aut (fix h) where
  hom := fixMap hc
  inv := fixMap hc.inv_right
  hom_inv_id := by
    ext m x
    exact Subtype.ext (aut_inv_hom_app g m x.1)
  inv_hom_id := by
    ext m x
    exact Subtype.ext (aut_hom_inv_app g m x.1)

theorem restr_app {X : Space κˣ} {h g : Aut X} (hc : Commute h g) (m : SimplexCategoryᵒᵖ) (x : (fix h).V.obj m) :
    ((restr hc).hom.hom.app m x).1 = g.hom.hom.app m x.1 := rfl

theorem restr_pow_app {X : Space κˣ} {h g : Aut X} (hc : Commute h g) (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (x : (fix h).V.obj m) : (((restr hc) ^ n).hom.hom.app m x).1 = (g ^ n).hom.hom.app m x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [aut_pow_succ_app, aut_pow_succ_app, ih]; rfl

def fixRestrIso {X : Space κˣ} (g : Aut X) (n : ℕ) (hc : Commute (g ^ n) g) : fix (restr hc) ≅ fix g where
  hom := fixLift g (fixι (restr hc) ≫ fixι (g ^ n)) (by
    ext m x
    exact congrArg Subtype.val x.2)
  inv := fixLift (restr hc) (fixLift (g ^ n) (fixι g) (by
      ext m x
      show (g ^ n).hom.hom.app m x.1 = x.1
      clear hc
      induction n with
      | zero => rfl
      | succ n ih => rw [aut_pow_succ_app, x.2]; exact ih)) (by
    ext m x
    exact Subtype.ext x.2)
  hom_inv_id := by
    ext m x
    rfl
  inv_hom_id := by
    ext m x
    rfl

def fixOneIso (X : Space κˣ) : fix (1 : Aut X) ≅ X where
  hom := fixι 1
  inv := fixLift 1 (𝟙 X) (by rfl)
  hom_inv_id := by
    ext m x
    rfl
  inv_hom_id := by
    ext m x
    rfl

end InductAux

open InductAux

theorem fix_induct {p : ℕ} (Q : ArtinAllFields.Tr.Space κˣ → Prop)
    (hQ : ∀ {X Y : ArtinAllFields.Tr.Space κˣ}, (X ≅ Y) → Q X → Q Y)
    (hFD : ∀ {X : ArtinAllFields.Tr.Space κˣ} (g : Aut X), ArtinAllFields.Tr.FinDim X → ArtinAllFields.Tr.FinDim (ArtinAllFields.Tr.fix g))
    (hP : ∀ {X : ArtinAllFields.Tr.Space κˣ} (g : Aut X), g ^ p = 1 → ArtinAllFields.Tr.FinDim X → Q X → Q (ArtinAllFields.Tr.fix g))
    (k : ℕ) {X : ArtinAllFields.Tr.Space κˣ} (g : Aut X) (hg : g ^ p ^ k = 1) (hX : ArtinAllFields.Tr.FinDim X) (h : Q X) :
    Q (ArtinAllFields.Tr.fix g) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero, pow_one] at hg
    subst hg
    exact hQ (fixOneIso X).symm h
  | succ k ih =>
    have hc : Commute (g ^ p ^ k) g := (Commute.refl g).pow_left _
    have hh : (g ^ p ^ k) ^ p = 1 := by rw [← pow_mul, ← pow_succ]; exact hg
    have h1 : Q (fix (g ^ p ^ k)) := hP _ hh hX h
    have hX1 : FinDim (fix (g ^ p ^ k)) := hFD _ hX
    have hg' : (restr hc) ^ p ^ k = 1 := by
      apply Aut.ext
      ext m x
      apply Subtype.ext
      exact (restr_pow_app hc (p ^ k) m x).trans x.2
    exact hQ (fixRestrIso g (p ^ k) hc) (ih (restr hc) hg' hX1 h1)

end ArtinAllFieldsProofs.SmithTheoryCounting
