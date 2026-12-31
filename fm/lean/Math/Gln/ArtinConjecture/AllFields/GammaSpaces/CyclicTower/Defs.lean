import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

open Multiplicative
variable (S : Type) {a b : ℕ}

abbrev Lat (a : ℕ) := ZMod a → S → Multiplicative ℤ

def Lat.rot (a : ℕ) : Multiplicative (ZMod a) →* MulAut (Lat S a) where
  toFun y :=
    { toFun t x := t (x - y.toAdd)
      invFun t x := t (x + y.toAdd)
      left_inv t := by simp
      right_inv t := by simp
      map_mul' _ _ := rfl }
  map_one' := MulEquiv.ext fun t => funext fun x => congrArg t (sub_zero x)
  map_mul' _ _ := MulEquiv.ext fun t => funext fun x => congrArg t (sub_sub x _ _).symm

@[simp] lemma Lat.rot_apply (y : Multiplicative (ZMod a)) (t : Lat S a) (x : ZMod a) : Lat.rot S a y t x = t (x - y.toAdd) := rfl

def cycMap (h : a ∣ b) : Multiplicative (ZMod b) →* Multiplicative (ZMod a) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod a)).toAddMonoidHom

def Lat.incl (h : a ∣ b) : Lat S a →* Lat S b where
  toFun t x := t (ZMod.castHom h _ x)
  map_one' := rfl
  map_mul' _ _ := rfl

def Lat.norm (a b : ℕ) [NeZero b] : Lat S b →* Lat S a where
  toFun t x := ∏ y : ZMod b with y.cast = x, t y
  map_one' := funext fun _ => Finset.prod_const_one
  map_mul' _ _ := funext fun _ => Finset.prod_mul_distrib

abbrev LayerGroup (a : ℕ) := Lat S a ⋊[Lat.rot S a] Multiplicative (ZMod a)
abbrev Mid (h : a ∣ b) := Lat S a ⋊[(Lat.rot S a).comp (cycMap h)] Multiplicative (ZMod b)

def Mid.down (h : a ∣ b) : Mid S h →* LayerGroup S a := SemidirectProduct.map (.id _) (cycMap h) fun _ => rfl

def Mid.up (h : a ∣ b) : Mid S h →* LayerGroup S b := SemidirectProduct.map (Lat.incl S h) (.id _) fun y =>
  MonoidHom.ext fun t => funext fun x => congrArg t (map_sub (ZMod.castHom h (ZMod a)) x y.toAdd).symm

def Mid.c (h : a ∣ b) : Mid S h := .inr (ofAdd (a : ZMod b))

lemma step (p k : ℕ) : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p k.le_succ

variable (p : ℕ) (κ : Type) [Field κ]

structure Ladder (n : ℕ) where
  X (k : ℕ) : KSp κ (SingleObj (LayerGroup S (p ^ k)))
  isMod : ∀ k ≤ n, IsMod p (X k)
  linked : ∀ k < n, Linked p (fun _ : Unit => cyc (Mid.c S (step p k)))
    ((scalarDiagramRestriction κ (Mid.down S (step p k)).toFunctor).obj (X k)) ((scalarDiagramRestriction κ (Mid.up S (step p k)).toFunctor).obj (X (k + 1)))

variable {S p κ} [Fact p.Prime] {n : ℕ} (L : Ladder S p κ n)

abbrev Ladder.layer (k : ℕ) : KSp κ (SingleObj (Lat S (p ^ n))) :=
  (scalarDiagramRestriction κ (SemidirectProduct.inl.comp (Lat.norm S (p ^ k) (p ^ n))).toFunctor).obj (L.X k)

def IsTwistedHomology {R Λ : Type} [CommRing R] [CommGroup Λ] (χ : κˣ → R) (X : KSp κ (SingleObj Λ)) (m i : ℕ)
    (E : ModuleCat.{0} (MonoidAlgebra R Λ)) : Prop :=
  ∃ e : (H (ZMod m) i).obj (X.obj (.star _, .star _)) ≃+ E, ∀ (t : Λ) (a : κˣ) x,
    e ((H (ZMod m) i).map (X.map (X := (.star _, .star _)) (Y := (.star _, .star _)) (t, a)) x) = MonoidAlgebra.single t (χ a) • e x

end ArtinAllFields.GammaSpaceModel
