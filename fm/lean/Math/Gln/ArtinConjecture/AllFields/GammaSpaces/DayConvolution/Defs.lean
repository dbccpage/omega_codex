import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open FinPt

namespace DayConvolution₂
variable {X Y Z W X' Y' Z' : GammaSet₂} {a b c a' b' K L : FinPt}

structure Pre (X Y : GammaSet₂) (K : FinPt) : Type 1 where
  {a b : FinPt}
  x : X.obj a
  y : Y.obj b
  f : smash a b ⟶ K

inductive Rel (X Y : GammaSet₂) (K : FinPt) : Pre X Y K → Pre X Y K → Prop
  | mk {a b a' b' : FinPt} (u : a ⟶ a') (v : b ⟶ b') (x : X.obj a) (y : Y.obj b) (f : smash a' b' ⟶ K) :
    Rel X Y K ⟨X.map u x, Y.map v y, f⟩ ⟨x, y, smashMap u v ≫ f⟩

lemma map_map (X : GammaSet₂) (f : a ⟶ b) (g : b ⟶ c) (x : X.obj a) : X.map g (X.map f x) = X.map (f ≫ g) x := by simp

lemma map_eq_self {f : a ⟶ a} (x : X.obj a) (h : f = 𝟙 a) : X.map f x = x := by simp [h]

lemma exists_fin (x : X.obj a) : ∃ (n : ℕ) (u : of (Fin n) ⟶ a) (y : _), X.map u y = x := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin a
  exact ⟨n, hom fun i => some (e.symm i), X.map (hom (L := of (Fin n)) fun i => some (e i)) x,
    (map_map ..).trans (map_eq_self _ (hom_ext fun i => by simp))⟩

instance : Small.{0} (Quot (Rel X Y K)) := by
  refine small_of_surjective (α := Σ m n : ℕ, X.obj (of (Fin m)) × Y.obj (of (Fin n)) × (smash (of (Fin m)) (of (Fin n)) ⟶ K))
    (f := fun s => Quot.mk _ ⟨s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩) ?_
  rintro ⟨x, y, f⟩
  obtain ⟨m, u, x, rfl⟩ := exists_fin x
  obtain ⟨n, v, y, rfl⟩ := exists_fin y
  exact ⟨⟨m, n, x, y, _⟩, (Quot.sound (.mk u v x y f)).symm⟩

def T (X Y : GammaSet₂) (K : FinPt) : Type := Shrink.{0} (Quot (Rel X Y K))

def T.mk (x : X.obj a) (y : Y.obj b) (f : smash a b ⟶ K) : T X Y K := equivShrink _ (Quot.mk _ ⟨x, y, f⟩)

lemma T.rel (u : a ⟶ a') (v : b ⟶ b') (x : X.obj a) (y : Y.obj b) (f : smash a' b' ⟶ K) :
    T.mk (X.map u x) (Y.map v y) f = T.mk x y (smashMap u v ≫ f) := congrArg (equivShrink _) (Quot.sound (.mk u v x y f))

lemma T.ind {P : T X Y K → Prop} (h : ∀ a b (x : X.obj a) (y : Y.obj b) f, P (T.mk x y f)) (z) : P z := by
  obtain ⟨⟨x, y, f⟩, rfl⟩ := (equivShrink.{0} (Quot (Rel X Y K))).surjective z
  exact h _ _ x y f

def Bal {α : Sort*} (φ : ∀ a b, X.obj a → Y.obj b → (smash a b ⟶ K) → α) : Prop :=
  ∀ ⦃a b a' b'⦄ (u : a ⟶ a') (v : b ⟶ b') x y f, φ _ _ (X.map u x) (Y.map v y) f = φ _ _ x y (smashMap u v ≫ f)

def T.lift {α : Sort*} (φ : ∀ a b, X.obj a → Y.obj b → (smash a b ⟶ K) → α) (h : Bal φ) (z : T X Y K) : α :=
  Quot.lift (fun s : Pre X Y K => φ _ _ s.x s.y s.f) (by rintro _ _ ⟨u, v, x, y, f⟩; exact h u v x y f)
    ((equivShrink.{0} (Quot (Rel X Y K))).symm z)

@[simp] lemma T.lift_mk {α : Sort*} (φ : ∀ a b, X.obj a → Y.obj b → (smash a b ⟶ K) → α) (h : Bal φ) (x y f) :
    T.lift φ h (T.mk x y f) = φ a b x y f := by
  unfold T.lift T.mk; erw [Equiv.symm_apply_apply]

def T.map (g : K ⟶ L) : T X Y K → T X Y L :=
  T.lift (fun _ _ x y f => T.mk x y (f ≫ g)) fun _ _ _ _ _ _ _ _ _ => by simp [T.rel]

@[simp] lemma T.map_mk (g : K ⟶ L) (x : X.obj a) (y : Y.obj b) (f) : T.map g (T.mk x y f) = T.mk x y (f ≫ g) := T.lift_mk ..

def _root_.ArtinAllFields.GammaSpaceModel.day (X Y : GammaSet₂) : GammaSet₂ where
  obj := T X Y
  map g := ↾T.map g
  map_id _ := ConcreteCategory.hom_ext _ _ <| T.ind fun _ _ _ _ _ => by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ <| T.ind fun _ _ _ _ _ => by simp

def pair (x : X.obj a) (y : Y.obj b) : (day X Y).obj (smash a b) := T.mk x y (𝟙 _)

lemma map_pair_eq (x : X.obj a) (y : Y.obj b) (f : smash a b ⟶ K) : (day X Y).map f (pair x y) = T.mk x y f := T.map_mk f x y _

lemma pair_map (u : a ⟶ a') (v : b ⟶ b') (x : X.obj a) (y : Y.obj b) :
    pair (X.map u x) (Y.map v y) = (day X Y).map (smashMap u v) (pair x y) := by
  rw [map_pair_eq]; exact (T.rel ..).trans (by rw [Category.comp_id])

lemma pair_left (u : a ⟶ a') (x : X.obj a) (y : Y.obj b) : pair (X.map u x) y = (day X Y).map (smashMap u (𝟙 b)) (pair x y) := by
  simp [← pair_map]

lemma pair_right (v : b ⟶ b') (x : X.obj a) (y : Y.obj b) : pair x (Y.map v y) = (day X Y).map (smashMap (𝟙 a) v) (pair x y) := by
  simp [← pair_map]

lemma exists_pair (z : (day X Y).obj K) : ∃ (a b : FinPt) (x : X.obj a) (y : Y.obj b) (f : _), (day X Y).map f (pair x y) = z :=
  T.ind (P := fun z => ∃ (a b : FinPt) (x : X.obj a) (y : Y.obj b) (f : _), (day X Y).map f (pair x y) = z)
    (fun a b x y f => ⟨a, b, x, y, f, map_pair_eq ..⟩) z

lemma exists_lift {α : Sort*} (φ : ∀ a b, X.obj a → Y.obj b → (smash a b ⟶ K) → α) (h : Bal φ) :
    ∃ ψ : (day X Y).obj K → α, ∀ a b x y f, ψ ((day X Y).map f (pair x y)) = φ a b x y f :=
  ⟨T.lift φ h, fun a b x y f => by rw [map_pair_eq]; exact T.lift_mk ..⟩

attribute [irreducible] day pair

lemma app_map (f : X ⟶ Y) (u : a ⟶ b) (x : X.obj a) : f.app b (X.map u x) = Y.map u (f.app a x) := by simp

lemma exists_desc (φ : ∀ a b, X.obj a → Y.obj b → Z.obj (smash a b))
    (h : ∀ ⦃a b a' b'⦄ (u : a ⟶ a') (v : b ⟶ b') x y, φ _ _ (X.map u x) (Y.map v y) = Z.map (smashMap u v) (φ _ _ x y)) :
    ∃ ψ : day X Y ⟶ Z, ∀ a b x y, ψ.app _ (pair x y) = φ a b x y := by
  choose ψ hψ using fun K => exists_lift (K := K) (fun a b x y f => Z.map f (φ a b x y)) fun _ _ _ _ _ _ _ _ _ => by simp [h]
  refine ⟨⟨fun K => ↾ψ K, fun K L g => ConcreteCategory.hom_ext _ _ fun z => ?_⟩, fun a b x y => by simpa using hψ _ a b x y (𝟙 _)⟩
  obtain ⟨a, b, x, y, f, rfl⟩ := exists_pair z
  change ψ L ((day X Y).map g ((day X Y).map f _)) = Z.map g (ψ K _)
  simp only [map_map, hψ]

lemma ext₂ {f g : day X Y ⟶ Z} (h : ∀ {a b} (x : X.obj a) (y : Y.obj b), f.app _ (pair x y) = g.app _ (pair x y)) : f = g :=
  GammaSet₂.hom_ext fun K z => by obtain ⟨a, b, x, y, u, rfl⟩ := exists_pair z; simp only [app_map, h]

lemma ext₃ {f g : day (day X Y) Z ⟶ W} (h : ∀ {a b c} (x : X.obj a) (y : Y.obj b) (z : Z.obj c),
    f.app _ (pair (pair x y) z) = g.app _ (pair (pair x y) z)) : f = g :=
  ext₂ fun w z => by obtain ⟨a, b, x, y, u, rfl⟩ := exists_pair w; simp only [pair_left, app_map, h]

lemma ext₃' {f g : day X (day Y Z) ⟶ W} (h : ∀ {a b c} (x : X.obj a) (y : Y.obj b) (z : Z.obj c),
    f.app _ (pair x (pair y z)) = g.app _ (pair x (pair y z))) : f = g :=
  ext₂ fun z w => by obtain ⟨a, b, x, y, u, rfl⟩ := exists_pair w; simp only [pair_right, app_map, h]

lemma exists_map (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ ψ : day X Y ⟶ day X' Y', ∀ a b x y, ψ.app _ (pair x y) = pair (f.app a x) (g.app b y) :=
  exists_desc _ fun _ _ _ _ _ _ _ _ => by simp only [app_map, pair_map]

def map (f : X ⟶ X') (g : Y ⟶ Y') : day X Y ⟶ day X' Y' := (exists_map f g).choose

@[simp] lemma map_pair (f : X ⟶ X') (g : Y ⟶ Y') (x y) : (map f g).app _ (pair x y) = pair (f.app a x) (g.app b y) :=
  (exists_map f g).choose_spec ..

@[simp] lemma map_id : map (𝟙 X) (𝟙 Y) = 𝟙 _ := ext₂ fun _ _ => by simp

@[reassoc (attr := simp)] lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    map f f' ≫ map g g' = map (f ≫ g) (f' ≫ g') := ext₂ fun _ _ => by simp

def smashSwap (a b : FinPt) : smash a b ⟶ smash b a := hom fun x => some x.swap
def as (a b c : FinPt) : smash a (smash b c) ⟶ smash (smash a b) c := hom fun x => some ((x.1, x.2.1), x.2.2)
def un (i : Option a) (b : FinPt) : b ⟶ smash a b := hom fun j => i.map (·, j)

lemma exists_swap (X Y : GammaSet₂) : ∃ ψ : day X Y ⟶ day Y X, ∀ a b x y, ψ.app _ (pair x y) = (day Y X).map (smashSwap b a) (pair y x) :=
  exists_desc _ fun _ _ _ _ u v _ _ => by
    simp only [pair_map, map_map]
    congr 3
    refine hom_ext fun k => ?_
    cases h : v.fn k.1 <;> cases h' : u.fn k.2 <;> simp [smashSwap, smashMap, h, h']

def swap (X Y : GammaSet₂) : day X Y ⟶ day Y X := (exists_swap X Y).choose

@[simp] lemma swap_pair (x y) : (swap X Y).app _ (pair x y) = (day Y X).map (smashSwap b a) (pair y x) := (exists_swap X Y).choose_spec ..

lemma as_nat {c'} (u : a ⟶ a') (v : b ⟶ b') (w : c ⟶ c') :
    smashMap u (smashMap v w) ≫ as _ _ _ = as _ _ _ ≫ smashMap (smashMap u v) w := hom_ext fun k => by
  cases h : u.fn k.1 <;> cases h' : v.fn k.2.1 <;> cases h'' : w.fn k.2.2 <;> simp [as, smashMap, h, h', h'']

lemma exists_assoc (X Y Z : GammaSet₂) : ∃ ψ : day (day X Y) Z ⟶ day X (day Y Z), ∀ a b c x y z,
    ψ.app _ (pair (pair x y) z) = (day X (day Y Z)).map (as a b c) (pair x (pair y z)) := by
  choose φ hφ using fun K c (z : Z.obj c) => exists_lift (K := K)
    (fun a b x y f => (day X (day Y Z)).map (as a b c ≫ smashMap f (𝟙 c)) (pair x (pair y z))) fun _ _ _ _ u v x y f => by
      dsimp only
      rw [pair_left v, pair_map, map_map, reassoc_of% as_nat, ← smashMap_comp, Category.comp_id]
  obtain ⟨ψ, h⟩ := exists_desc (Z := day X (day Y Z)) (fun K c w z => φ K c z w) fun _ _ _ _ u v w z => by
    obtain ⟨a, b, x, y, f, rfl⟩ := exists_pair w
    simp only [map_map, hφ, pair_right, reassoc_of% as_nat, Category.assoc, ← smashMap_comp, smashMap_id, Category.comp_id, Category.id_comp]
  exact ⟨ψ, fun a b c x y z => (h ..).trans (by simpa using hφ _ c z a b x y (𝟙 _))⟩

def assoc (X Y Z : GammaSet₂) : day (day X Y) Z ⟶ day X (day Y Z) := (exists_assoc X Y Z).choose

@[simp] lemma assoc_pair (x y z) :
    (assoc X Y Z).app _ (pair (pair x y) z) = (day X (day Y Z)).map (as a b c) (pair x (pair y z)) := (exists_assoc X Y Z).choose_spec ..

lemma exists_unit (X : GammaSet₂) : ∃ ψ : day GammaSet₂.unit X ⟶ X, ∀ a b (i : GammaSet₂.unit.obj a) x, ψ.app _ (pair i x) = X.map (un i b) x :=
  exists_desc _ fun a b _ _ u v i _ => by
    have (i : Option a) : v ≫ un (i.bind u.fn) _ = un i b ≫ smashMap u v := hom_ext fun k => by
      obtain _ | i := i
      · simp [un]
      · cases h : v.fn k <;> cases h' : u.fn i <;> simp [un, smashMap, h, h']
    simp only [map_map]
    exact congrArg (X.map · _) (this i)

def unit (X : GammaSet₂) : day GammaSet₂.unit X ⟶ X := (exists_unit X).choose

@[simp] lemma unit_pair (i : GammaSet₂.unit.obj a) (x) : (unit X).app _ (pair i x) = X.map (un i b) x := (exists_unit X).choose_spec ..

@[reassoc] lemma swap_nat (f : X ⟶ X') (g : Y ⟶ Y') : map f g ≫ swap _ _ = swap _ _ ≫ map g f := ext₂ fun _ _ => by simp

@[reassoc] lemma assoc_nat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    map (map f g) h ≫ assoc _ _ _ = assoc _ _ _ ≫ map f (map g h) := ext₃ fun _ _ _ => by simp

@[reassoc] lemma unit_nat (f : X ⟶ X') : map (𝟙 _) f ≫ unit _ = unit _ ≫ f := ext₂ fun _ _ => by simp

end DayConvolution₂
end ArtinAllFields.GammaSpaceModel
