import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IntegralDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.DirectSystemDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
open GammaSpaceModel
variable (C : Type) [SmallCategory C] (S : Type) (p k : ℕ)

abbrev LayerCategory : Type := C × SingleObj (LayerGroup S (p ^ k))
abbrev LinkCategory : Type := C × SingleObj (Mid S (step p k))

abbrev LinkCategory.down : LinkCategory C S p k ⥤ LayerCategory C S p k := sc C (Mid.down S (step p k))
abbrev LinkCategory.up : LinkCategory C S p k ⥤ LayerCategory C S p (k + 1) := sc C (Mid.up S (step p k))
abbrev LinkCategory.gen (c : LinkCategory C S p k) : c ⟶ c := (𝟙 c.1, Mid.c S (step p k))
abbrev LayerCategory.lat : C × SingleObj (GammaSpaceModel.Lat S (p ^ k)) ⥤ LayerCategory C S p k := sc C SemidirectProduct.inl

def cycles (M : Type) [AddCommGroup M] [DifferentialGrading M] (n : ℤ) : AddSubgroup M := DifferentialGrading.X n ⊓ (d : M →+ M).ker

variable {S p} {κ : Type} [Field κ] {n m : ℕ}

def HasHomology (L : Ladders S p κ n) (k : ℕ) (E : Cx m ((ℕ × SingleObj (GammaSpaceModel.Lat S (p ^ k))) × SingleObj κˣ)) : Prop :=
  ∀ i : ℕ, ∃ e : ∀ c, cycles (E.M ((c, .star _), .star _)) i →+ (H (ZMod m) i).obj (L.obj k c),
    (∀ c, Function.Surjective (e c)) ∧ (∀ c x, e c x = 0 ↔ ∃ y, d y = x.1) ∧ ∀ c c' (h : c ≤ c') (t : GammaSpaceModel.Lat S (p ^ k)) (a : κˣ)
      (x : cycles (E.M ((c, .star _), .star _)) i) (x' : cycles (E.M ((c', .star _), .star _)) i),
      E.map (i := ((c, .star _), .star _)) (j := ((c', .star _), .star _)) ((homOfLE h, t), a) x.1 = x'.1 → (H (ZMod m) i).map (L.map h t a) (e c x) = e c' x'

structure IsColim {J : Type} [SmallCategory J] (E : Cx m (J × ℕ)) (E' : Cx m J) where
  ι : ∀ c l, E.M (c, l) →+ E'.M c
  isHom : ∀ c l, IsHom 0 (ι c l)
  nat : ∀ {c c' l l'} (φ : c ⟶ c') (h : l ≤ l') x, ι c' l' (E.map (i := (c, l)) (j := (c', l')) (φ, homOfLE h) x) = E'.map φ (ι c l x)
  surj : ∀ c y, ∃ l x, ι c l x = y
  ker : ∀ c l x, ι c l x = 0 → ∃ (l' : ℕ) (h : l ≤ l'), E.map (i := (c, l)) (j := (c, l')) (𝟙 c, homOfLE h) x = 0

abbrev byLevel {C G B : Type} [SmallCategory C] [SmallCategory G] [SmallCategory B] : ((C × G) × B) × ℕ ⥤ ((ℕ × C) × G) × B where
  obj x := (((x.2, x.1.1.1), x.1.1.2), x.1.2)
  map f := (((f.2, f.1.1.1), f.1.1.2), f.1.2)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (p) [StableData p] [Stable p] [ChainData p]

variable (S κ n) in
structure LiftLadder where
  T : ∀ k ≤ n, Cx p (LayerCategory C S p k × SingleObj κˣ)
  lift : ∀ k h, Lift (T k h)
  isMod : ∀ k h, Pat.IsMod (T k h)
  tied : ∀ k (h : k < n), Tied (LinkCategory.gen C S p k) (LinkCategory.down C S p k) (LinkCategory.up C S p k) (lift k h.le) (lift (k + 1) h)

variable {p C} in
def LiftLadder.HasChains (L : LiftLadder C S p κ n) (h : k ≤ n) {j : ℕ} (E : Cx (p ^ j) ((C × SingleObj (GammaSpaceModel.Lat S (p ^ k))) × SingleObj κˣ)) : Prop :=
  ∃ N ρ f, IsRed E N ρ ∧ Integral ((L.lift k h).comap (ix κˣ (LayerCategory.lat C S p k))) E N ρ f ∧ ∀ c, IsQuasiIsomorphism (f c)

class LadderLaw : Prop where
  ladder {S κ : Type} [Finite S] [Field κ] [CharP κ p] [PerfectRing κ p] {n : ℕ} (L : LiftLadder ℕ S p κ n) :
    ∃ L' : Ladders S p κ n, ∀ k h (j : ℕ) (E : Cx (p ^ j) _), L.HasChains k h E → HasHomology L' k E
  colim {S κ : Type} [Field κ] {n : ℕ} (L : LiftLadder (ℕ × ℕ) S p κ n) :
    ∃ L' : Ladders S p κ n, ∀ k h (j : ℕ) (E : Cx (p ^ j) _) E', L.HasChains k h E → IsColim (E.comap byLevel) E' → HasHomology L' k E'
  colimOn {S κ C : Type} [Preorder C] (u : ℕ × ℕ ⥤ C) [Field κ] {n : ℕ} (L : LiftLadder C S p κ n) :
    ∃ L' : Ladders S p κ n, ∀ k h (j : ℕ) (E : Cx (p ^ j) _) E', L.HasChains k h E →
      IsColim ((E.comap (ix κˣ (u.prod (𝟭 _)))).comap byLevel) E' → HasHomology L' k E'

end ArtinAllFields.SphereSpectrum.Pat
