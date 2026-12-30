import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Basic
set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace ArtinGaloisProofs.CochainModelStabilisers

variable {R : Type} [CommRing R] {ι : Type}

def piL {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (B i)] (φ : ∀ i, A i →ₗ[R] B i) : (∀ i, A i) →ₗ[R] (∀ i, B i) where
  toFun x i := φ i (x i)
  map_add' x y := funext fun i => map_add (φ i) (x i) (y i)
  map_smul' c x := funext fun i => map_smul (φ i) c (x i)

def piCochainComplex₂ (K : ι → CochainComplex (ModuleCat.{0} R) ℕ) : CochainComplex (ModuleCat.{0} R) ℕ where
  X q := ModuleCat.of R (∀ i, (K i).X q)
  d p q := ModuleCat.ofHom (piL fun i => ((K i).d p q).hom)
  shape p q h := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => by
    change ((K i).d p q).hom (x i) = 0
    rw [(K i).shape p q h]; rfl)
  d_comp_d' p q s _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => by
    change ((K i).d q s).hom (((K i).d p q).hom (x i)) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, (K i).d_comp_d]
    rfl)

theorem piCx_d_hom_apply (K : ι → CochainComplex (ModuleCat.{0} R) ℕ) (p q : ℕ) (x : (piCochainComplex₂ K).X p) (i : ι) :
    (((piCochainComplex₂ K).d p q).hom x) i = ((K i).d p q).hom (x i) := rfl

def piHom {K L : ι → CochainComplex (ModuleCat.{0} R) ℕ} (f : ∀ i, K i ⟶ L i) : piCochainComplex₂ K ⟶ piCochainComplex₂ L where
  f q := ModuleCat.ofHom (piL fun i => ((f i).f q).hom)
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
    congrArg (fun φ => (ModuleCat.Hom.hom φ) (x i)) ((f i).comm p q))

theorem piHom_apply {K L : ι → CochainComplex (ModuleCat.{0} R) ℕ} (f : ∀ i, K i ⟶ L i) (q : ℕ)
    (x : (piCochainComplex₂ K).X q) (i : ι) : (((piHom f).f q).hom x) i = ((f i).f q).hom (x i) := rfl

theorem piHom_comp {K L M : ι → CochainComplex (ModuleCat.{0} R) ℕ} (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ M i) :
    piHom f ≫ piHom g = piHom (fun i => f i ≫ g i) :=
  HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => rfl)

theorem piHom_id (K : ι → CochainComplex (ModuleCat.{0} R) ℕ) : piHom (fun i => 𝟙 (K i)) = 𝟙 (piCochainComplex₂ K) :=
  HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => rfl)

def piHtpy {K L : ι → CochainComplex (ModuleCat.{0} R) ℕ} {f g : ∀ i, K i ⟶ L i} (h : ∀ i, Homotopy (f i) (g i)) :
    Homotopy (piHom f) (piHom g) where
  hom p q := ModuleCat.ofHom (piL fun i => ((h i).hom p q).hom)
  zero p q hpq := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => by
    change ((h i).hom p q).hom (x i) = 0
    rw [(h i).zero p q hpq]; rfl)
  comm q := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => by
    have e := congrArg (fun φ => (ModuleCat.Hom.hom φ) (x i)) ((h i).comm q)
    simp only [dNext, prevD, AddMonoidHom.mk'_apply, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply] at e ⊢
    exact e)

def piHomotopyEquiv {K L : ι → CochainComplex (ModuleCat.{0} R) ℕ} (e : ∀ i, HomotopyEquiv (K i) (L i)) :
    HomotopyEquiv (piCochainComplex₂ K) (piCochainComplex₂ L) where
  hom := piHom fun i => (e i).hom
  inv := piHom fun i => (e i).inv
  homotopyHomInvId := (Homotopy.ofEq (piHom_comp _ _)).trans
    ((piHtpy fun i => (e i).homotopyHomInvId).trans (Homotopy.ofEq (piHom_id K)))
  homotopyInvHomId := (Homotopy.ofEq (piHom_comp _ _)).trans
    ((piHtpy fun i => (e i).homotopyInvHomId).trans (Homotopy.ofEq (piHom_id L)))

theorem piHE_hom_eq_piHom {K L : ι → CochainComplex (ModuleCat.{0} R) ℕ} (e : ∀ i, HomotopyEquiv (K i) (L i)) :
    (piHomotopyEquiv e).hom = piHom fun i => (e i).hom := rfl
theorem piHE_inv_eq_piHom {K L : ι → CochainComplex (ModuleCat.{0} R) ℕ} (e : ∀ i, HomotopyEquiv (K i) (L i)) :
    (piHomotopyEquiv e).inv = piHom fun i => (e i).inv := rfl

end ArtinGaloisProofs.CochainModelStabilisers
