import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Adjunction
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.SmithTheorem
open CategoryTheory Limits Opposite MonoidalCategory ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A Λ V : Type} [CommGroup A] [CommRing Λ] [AddCommGroup V] [Module Λ V] {m n : SimplexCategoryᵒᵖ} {χ : A →* Λ}
  {L L' : SimplicialObject (ModuleCat.{0} Λ)}

section
variable {E E' : GSp}

variable (Λ) in
def sl : GSp ⥤ SimplicialObject (ModuleCat.{0} Λ) := underivedChains Λ

variable (Λ) in
def lm (x : GammaElement E n .one) : ((sl Λ).obj E).obj n := linMk Λ x

def boolFoldMap : FinPt.of Bool ⟶ .one := FinPt.ind .univ
def ipr (b : Bool) : FinPt.of Bool ⟶ .one := FinPt.ind {b}

@[simp] lemma lm_add (x : GammaElement E n (.of Bool)) : lm Λ (gm boolFoldMap x) = lm Λ (gm (ipr true) x) + lm Λ (gm (ipr false) x) := linMk_rel Λ x
@[simp] lemma lm_nul_eq_zero (x : GammaElement E n .one) : lm Λ (basePointUnder x) = 0 := linMk_null Λ x
@[simp] lemma map_lm (θ : m ⟶ n) (x : GammaElement E m .one) : ((sl Λ).obj E).map θ (lm Λ x) = lm Λ (fc θ x) := lin_map_mk Λ _ _
@[simp] lemma app_lm (f : E ⟶ E') (x : GammaElement E n .one) : ((sl Λ).map f).app n (lm Λ x) = lm Λ (ap f x) := lin_map_mk Λ _ _

lemma lm_ext {f g : ((sl Λ).obj E).obj n →ₗ[Λ] V} (h : ∀ x, f (lm Λ x) = g (lm Λ x)) : f = g := lin_ext h

lemma sl_ext {f g : (sl Λ).obj E ⟶ L} (h : ∀ n x, f.app n (lm Λ x) = g.app n (lm Λ x)) : f = g :=
  NatTrans.ext (funext fun n => ModuleCat.hom_ext (lm_ext (h n)))

variable (Λ) in
lemma exists_lm (f : GammaElement E n .one → V) (h : ∀ x, f (gm boolFoldMap x) = f (gm (ipr true) x) + f (gm (ipr false) x)) :
    ∃ g : ((sl Λ).obj E).obj n →ₗ[Λ] V, ∀ x, g (lm Λ x) = f x := ⟨linDesc Λ f h, linDesc_mk Λ (X := E.obj n) f h⟩

lemma form_app_simplicialOp (w : (sl Λ).obj E ⟶ L) (θ : m ⟶ n) (x) : w.app n (lm Λ (fc θ x)) = L.map θ (w.app m (lm Λ x)) := by
  rw [← map_lm, NatTrans.naturality_apply]

def mkForm (f : ∀ n, ((sl Λ).obj E).obj n →ₗ[Λ] L.obj n) (h : ∀ m n (θ : m ⟶ n) x, f n (lm Λ (fc θ x)) = L.map θ (f m (lm Λ x))) :
    (sl Λ).obj E ⟶ L where
  app n := ModuleCat.ofHom (f n)
  naturality m n θ := ModuleCat.hom_ext (lm_ext fun x => (congrArg (f n) (map_lm θ x)).trans (h m n θ x))
end

variable {E : Action GSp A} {Y Y' : Space A}

variable (χ) in
def gen (y : Y.V.obj n) : ((linearize χ).obj Y).obj n := TwistedCoefficientModule.of χ y

@[simp] lemma gen_smul (a : A) (y : Y.V.obj n) : gen χ (a • y) = χ a • gen χ y := TwistedCoefficientModule.of_smul χ a y
@[simp] lemma map_gen (θ : m ⟶ n) (y : Y.V.obj m) : ((linearize χ).obj Y).map θ (gen χ y) = gen χ (Y.V.map θ y) :=
  TwistedCoefficientModule.map_of χ _ (face_smul θ) y
@[simp] lemma app_gen (f : Y ⟶ Y') (y : Y.V.obj n) : ((linearize χ).map f).app n (gen χ y) = gen χ (f.hom.app n y) :=
  TwistedCoefficientModule.map_of χ _ (hom_smul f) y
lemma gen_stuck (hχ : Faithful χ) {y : Y.V.obj n} (h : Stuck A y) : gen χ y = 0 := h.elim fun _ h => hχ.of_eq_zero h.1 h.2
lemma gen_ext {f g : ((linearize χ).obj Y).obj n →ₗ[Λ] V} (h : ∀ y, f (gen χ y) = g (gen χ y)) : f = g := TwistedCoefficientModule.hom_ext χ h

variable (χ) in
lemma exists_gen (f : Y.V.obj n → V) (h : ∀ (a : A) y, f (a • y) = χ a • f y) :
    ∃ g : ((linearize χ).obj Y).obj n →ₗ[Λ] V, ∀ y, g (gen χ y) = f y := ⟨TwistedCoefficientModule.lift χ f h, TwistedCoefficientModule.lift_of χ f h⟩

lemma exists_pair (hχ : Faithful χ) (f : Y.V.obj n → GammaElement E.V n .one → V) (h₁ : ∀ (a : A) y e, f (a • y) e = χ a • f y e)
    (h₂ : ∀ (a : A) y e, f y (a • e) = χ a • f y e) (h₃ : ∀ y e, f y (gm boolFoldMap e) = f y (gm (ipr true) e) + f y (gm (ipr false) e)) :
    ∃ g : ((sl Λ).obj (smash Y E).V).obj n →ₗ[Λ] V, ∀ y e, g (lm Λ (pair y e)) = f y e := by
  refine (exists_lm Λ (pairLift f (by simp [h₁, h₂]) ?_) (pair_ind h₃)).imp fun g h y e => h _
  rintro y e ⟨a, ha, hy⟩
  obtain ⟨g, hg⟩ := exists_lm Λ (f y) (h₃ y)
  rw [← hg, lm_nul_eq_zero, map_zero, eq_comm, ← (hχ a ha).smul_eq_zero, sub_smul, ← h₁, hy, one_smul, sub_self]

variable (χ) in
def IsEquivariantForm₄ (w : (sl Λ).obj E.V ⟶ L) : Prop := ∀ n (a : A) (x : GammaElement E.V n .one), w.app n (lm Λ (a • x)) = χ a • w.app n (lm Λ x)

variable {w : (sl Λ).obj E.V ⟶ L}

lemma IsEquivariantForm₄.comp (h : IsEquivariantForm₄ χ w) (f : L ⟶ L') : IsEquivariantForm₄ χ (w ≫ f) := fun n a x => by simp [h n]

lemma exists_smashForm (hχ : Faithful χ) (h : IsEquivariantForm₄ χ w) (Y : Space A) : ∃ g : (sl Λ).obj (smash Y E).V ⟶ (linearize χ).obj Y ⊗ L,
    ∀ n y e, g.app n (lm Λ (pair y e)) = gen χ y ⊗ₜ[Λ] w.app n (lm Λ e) := by
  choose g hg using fun n => exists_pair (Y := Y) (E := E) (n := n) hχ (fun y e => gen χ y ⊗ₜ[Λ] w.app n (lm Λ e))
    (by simp [TensorProduct.smul_tmul']) (by simp [h n]) (by simp [TensorProduct.tmul_add])
  refine ⟨mkForm g fun m n θ => pair_ind fun y e => (hg n (Y.V.map θ y) (fc θ e)).trans (.trans ?_ (congrArg _ (hg m y e).symm)), hg⟩
  rw [← map_gen, form_app_simplicialOp]; rfl

def smashForm (hχ : Faithful χ) (h : IsEquivariantForm₄ χ w) (Y : Space A) : (sl Λ).obj (smash Y E).V ⟶ (linearize χ).obj Y ⊗ L :=
  (exists_smashForm hχ h Y).choose

lemma smashForm_pair (hχ : Faithful χ) (h : IsEquivariantForm₄ χ w) (y : Y.V.obj n) (e) :
    (smashForm hχ h Y).app n (lm Λ (pair y e)) = gen χ y ⊗ₜ[Λ] w.app n (lm Λ e) := (exists_smashForm hχ h Y).choose_spec n y e

lemma IsEquivariantForm₄.smash (hχ : Faithful χ) (h : IsEquivariantForm₄ χ w) (Y : Space A) : IsEquivariantForm₄ χ (smashForm hχ h Y) := fun n a => pair_ind fun y e => by
  rw [← pair_smul, smashForm_pair, smashForm_pair, h, TensorProduct.tmul_smul]; rfl

lemma smashForm_nat (hχ : Faithful χ) (h : IsEquivariantForm₄ χ w) {E' : Action GSp A} {w' : (sl Λ).obj E'.V ⟶ L'} (h' : IsEquivariantForm₄ χ w') (f : Y ⟶ Y')
    (g : E ⟶ E') (u : L ⟶ L') (c : (sl Λ).map g.hom ≫ w' = w ≫ u) :
    (sl Λ).map (smashMap f g).hom ≫ smashForm hχ h' Y' = smashForm hχ h Y ≫ ((linearize χ).map f ⊗ₘ u) :=
  sl_ext fun n => pair_ind fun y e => by
    rw [NatTrans.comp_app, NatTrans.comp_app, ModuleCat.comp_apply, ModuleCat.comp_apply, app_lm, smashMap_pair, smashForm_pair,
      smashForm_pair, ← app_gen, ← app_lm, ← ModuleCat.comp_apply, ← NatTrans.comp_app, c]
    rfl

end ArtinAllFields.GammaSpaceModel.Dual
