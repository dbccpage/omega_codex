import Mathlib
import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum
open Ch

structure Cx (p : ℕ) (J : Type) [SmallCategory J] where
  M : J → Type
  [grp : ∀ j, AddCommGroup (M j)]
  [mod : ∀ j, Module (ZMod p) (M j)]
  [dg : ∀ j, DifferentialGrading (M j)]
  isDG : ∀ j, IsDifferentialGraded (ZMod p) (M j)
  map : ∀ {i j}, (i ⟶ j) → M i →+ M j
  isHom : ∀ {i j} (φ : i ⟶ j), IsHom 0 (map φ)
  map_id : ∀ j x, map (𝟙 j) x = x
  map_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) x, map (φ ≫ ψ) x = map ψ (map φ x)

attribute [instance] Cx.grp Cx.mod Cx.dg

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]

abbrev Cx.comap (Y : Cx p J) (u : I ⥤ J) : Cx p I where
  M i := Y.M (u.obj i)
  isDG _ := Y.isDG _
  map φ := Y.map (u.map φ)
  isHom _ := Y.isHom _
  map_id _ _ := by rw [u.map_id, Y.map_id]
  map_comp _ _ _ := by rw [u.map_comp, Y.map_comp]

section
variable (u : I ⥤ J) (X : Cx p I) (Y : Cx p J) (e : ℤ) (f : ∀ i, X.M i → Y.M (u.obj i))

structure IsNat : Prop where
  add : ∀ i x y, f i (x + y) = f i x + f i y
  deg : ∀ i, Deg e (f i)
  nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map (u.map φ) (f i x)

structure IsMap : Prop extends IsNat u X Y e f where
  comm : ∀ i x, d (f i x) = f i (d x)

def Null : Prop := ∃ h, IsNat u X Y (e + 1) h ∧ ∀ i x, f i x = d (h i x) + h i (d x)
end

namespace Cx
variable (X Y Z : Cx p J)

structure IsBasis {B : Type} (o : B → J) (x : ∀ b, X.M (o b)) : Prop where
  deg : ∀ b, ∃ n, x b ∈ DifferentialGrading.X n
  basis : ∀ j, Function.Bijective (Finsupp.linearCombination (ZMod p) fun s : Σ b, o b ⟶ j => X.map s.2 (x s.1))

def Free : Prop := ∃ (B : Type) (o : B → J) (x : _), X.IsBasis o x

structure Tens where
  mul : ∀ j, X.M j →ₗ[ZMod p] Y.M j →ₗ[ZMod p] Z.M j
  isTensorProduct : ∀ j, IsTensorProduct (mul j)
  deg : ∀ j {m n x y}, x ∈ DifferentialGrading.X m → y ∈ DifferentialGrading.X n → mul j x y ∈ DifferentialGrading.X (m + n)
  d_mul : ∀ j {m : ℤ} {x} y, x ∈ DifferentialGrading.X m → d (mul j x y) = mul j (d x) y + m.negOnePow • mul j x (d y)
  nat : ∀ {i j} (φ : i ⟶ j) x y, Z.map φ (mul i x y) = mul j (X.map φ x) (Y.map φ y)

structure Means where
  mean : ∀ j, (Fin p → X.M j) → X.M j
  deg : ∀ j (x : X.M j), x ∈ DifferentialGrading.X 0
  nat : ∀ {i j} (φ : i ⟶ j) v, X.map φ (mean i v) = mean j (X.map φ ∘ v)
  emb : ∀ j, ∃ (R : Type) (_ : CommRing R) (ι : X.M j →+ R), IsReduced R ∧ (p : R) = 0 ∧ Function.Injective ι ∧
    ∀ v, ι (mean j v) ^ p = ∏ k, ι (v k)

structure Unit extends X.Means where
  one : ∀ j, X.M j
  bijective : ∀ j, Function.Bijective fun c : ZMod p => c • one j
  map_one : ∀ {i j} (φ : i ⟶ j), X.map φ (one i) = one j
  mean_one : ∀ j, mean j (fun _ => one j) = one j

end Cx

class StableData (p : ℕ) where
  Lift : ∀ {J : Type} [SmallCategory J], Cx p J → Type 1
  Sph : ∀ {I J : Type} [SmallCategory I] [SmallCategory J] (u : I ⥤ J) {X : Cx p I} {Y : Cx p J},
    Lift X → Lift Y → ℤ → (∀ i, X.M i → Y.M (u.obj i)) → Prop
  tens : ∀ {J : Type} [SmallCategory J] {X Y Z : Cx p J}, X.Tens Y Z → Lift X → Lift Y → Lift Z
  witt : ∀ {J : Type} [SmallCategory J] {X : Cx p J}, X.Means → Lift X

export StableData (Lift Sph tens witt)

variable (p) [StableData p]

structure CatLaws (I J K : Type) [SmallCategory I] [SmallCategory J] [SmallCategory K] : Prop where
  isMap {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} {a : Lift X} {b : Lift Y} {e f} : Sph u a b e f → IsMap u X Y e f
  id {X : Cx p I} (a : Lift X) : Sph (𝟭 I) a a 0 fun _ x => x
  ext {X : Cx p I} {a b : Lift X} : Sph (𝟭 I) a b 0 (fun _ x => x) → a = b
  comp {u : I ⥤ J} {v : J ⥤ K} {X : Cx p I} {Y : Cx p J} {Z : Cx p K} {a : Lift X} {b : Lift Y} {c : Lift Z} {e e' f g} :
    Sph u a b e f → Sph v b c e' g → Sph (u ⋙ v) a c (e + e') fun i x => g _ (f i x)
  add {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} {a : Lift X} {b : Lift Y} {e f g} :
    Sph u a b e f → Sph u a b e g → Sph u a b e fun i x => f i x + g i x
  null {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} (a : Lift X) (b : Lift Y) {e f} : Null u X Y e f → Sph u a b e f
  whisker {u v : I ⥤ J} {X : Cx p I} {Y : Cx p J} {a : Lift X} {b : Lift Y} {e f} (α : u ⟶ v) :
    Sph u a b e f → Sph v a b e fun i x => Y.map (α.app i) (f i x)
  exists_source {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} (b : Lift Y) {e f} : IsMap u X Y e f → (∀ i, IsQuasiIsomorphism (f i)) → ∃ a : Lift X, Sph u a b e f
  exists_target {X Y : Cx p I} (a : Lift X) {e f} : IsMap (𝟭 I) X Y e f → (∀ i, IsQuasiIsomorphism (f i)) → ∃ b : Lift Y, Sph (𝟭 I) a b e f
  cancel_target {u : I ⥤ J} {v : J ⥤ K} {X : Cx p I} {Y : Cx p J} {Z : Cx p K} {a : Lift X} {b : Lift Y} {c : Lift Z} {e e' f g} :
    IsMap u X Y e f → Sph v b c e' g → (∀ j, IsQuasiIsomorphism (g j)) → Sph (u ⋙ v) a c (e + e') (fun i x => g _ (f i x)) → Sph u a b e f
  cancel_source {u : I ⥤ J} {X Y : Cx p I} {Z : Cx p J} {a : Lift X} {b : Lift Y} {c : Lift Z} {e e' f g} :
    Sph (𝟭 I) a b e f → (∀ i, IsQuasiIsomorphism (f i)) → IsMap u Y Z e' g → Sph u a c (e + e') (fun i x => g i (f i x)) → Sph u b c e' g

structure KanLaws (I J : Type) [SmallCategory I] [SmallCategory J] : Prop where
  exists_kan {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} (a : Lift X) {f} {B : Type} {o : B → I} {x} : IsMap u X Y 0 f → X.IsBasis o x →
    Y.IsBasis (fun b => u.obj (o b)) (fun b => f _ (x b)) → ∃ b : Lift Y, Sph u a b 0 f
  rigid {u : I ⥤ J} {T X : Cx p J} {S U : Cx p I} {t : Lift T} {x : Lift X} {s : Lift S} {x' : Lift (X.comap u)} {w : Lift U} {a c e f} :
    T.Free → S.Free → Sph u s t 0 a → Sph u x' x 0 (fun _ y => y) → Sph (𝟭 I) x' w 0 c →
    (∀ n ≤ e, ∀ h, IsMap (𝟭 I) S U n h → ∃ g, IsMap (𝟭 J) T X n g ∧ Null (𝟭 I) S U n fun i y => h i y - c i (g _ (a i y))) →
    (∀ n < e, ∀ g, IsMap (𝟭 J) T X n g → Null (𝟭 I) S U n (fun i y => c i (g _ (a i y))) → Null (𝟭 J) T X n g) →
    IsMap (𝟭 J) T X e f → Sph (𝟭 I) s w e (fun i y => c i (f _ (a i y))) → Sph (𝟭 J) t x e f

structure TensLaws (I J : Type) [SmallCategory I] [SmallCategory J] : Prop where
  map {u : I ⥤ J} {X Y Z : Cx p I} {X' Y' Z' : Cx p J} (β : X.Tens Y Z) (β' : X'.Tens Y' Z') {a b a' b' e f g h} :
    Sph u a a' 0 f → Sph u b b' e g → IsMap u Z Z' e h → (∀ i x y, h i (β.mul i x y) = β'.mul _ (f i x) (g i y)) →
    Sph u (tens β a b) (tens β' a' b') e h
  comm {X Y Z : Cx p I} (β : X.Tens Y Z) (β' : Y.Tens X Z) (a b) :
    (∀ i (m n : ℤ), ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, β.mul i x y = (m * n).negOnePow • β'.mul i y x) →
    Sph (𝟭 I) (tens β a b) (tens β' b a) 0 fun _ z => z
  assoc {X Y Z A B W : Cx p I} (α : X.Tens Y A) (α' : A.Tens Z W) (β : Y.Tens Z B) (β' : X.Tens B W) (a b c) :
    (∀ i x y z, α'.mul i (α.mul i x y) z = β'.mul i x (β.mul i y z)) →
    Sph (𝟭 I) (tens α' (tens α a b) c) (tens β' a (tens β b c)) 0 fun _ z => z
  one {U X : Cx p I} (o : U.Unit) (β : U.Tens X X) (a) : (∀ i x, β.mul i (o.one i) x = x) →
    Sph (𝟭 I) (tens β (witt o.toMeans) a) a 0 fun _ z => z

structure WittLaws (I J : Type) [SmallCategory I] [SmallCategory J] : Prop where
  map {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} (m : X.Means) (n : Y.Means) {f} : IsMap u X Y 0 f →
    (∀ i v, f i (m.mean i v) = n.mean _ (f i ∘ v)) → Sph u (witt m) (witt n) 0 f
  tens {X Y Z : Cx p I} (β : X.Tens Y Z) (l : X.Means) (m : Y.Means) (n : Z.Means) :
    (∀ i v w, n.mean i (fun k => β.mul i (v k) (w k)) = β.mul i (l.mean i v) (m.mean i w)) →
    Sph (𝟭 I) (tens β (witt l) (witt m)) (witt n) 0 fun _ z => z

structure PicLaws (G : Type) [Group G] : Prop where
  exists_inv {U : Cx p (SingleObj G)} (o : U.Unit) (β : U.Tens U U) (a) : (∀ i x, β.mul i (o.one i) x = x) →
    ∃ b, Sph (𝟭 _) (tens β a b) (witt o.toMeans) 0 fun _ z => z
  sqrt {U : Cx p (SingleObj G)} (o : U.Unit) (β : U.Tens U U) (a) : (∀ i x, β.mul i (o.one i) x = x) →
    Sph (𝟭 _) (tens β a a) (witt o.toMeans) 0 (fun _ z => z) → Sph (𝟭 _) a (witt o.toMeans) 0 fun _ z => z

class Stable : Prop where
  cat (I J K : Type) [SmallCategory I] [SmallCategory J] [SmallCategory K] : CatLaws p I J K
  kan (I J : Type) [SmallCategory I] [SmallCategory J] : KanLaws p I J
  tens (I J : Type) [SmallCategory I] [SmallCategory J] : TensLaws p I J
  witt (I J : Type) [SmallCategory I] [SmallCategory J] : WittLaws p I J
  pic (G : Type) [Group G] : PicLaws p G

end ArtinAllFields.SphereSpectrum
