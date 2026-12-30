import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.DirectSystemDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Cones
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

variable (p : ℕ) {κ : Type} [Field κ] {I I' J : Type} [SmallCategory I] [SmallCategory I'] [SmallCategory J]
  {𝓘 𝓙 : Type*} [Category* 𝓘] [Category* 𝓙]

def IsTateEquivalence {X Y : J ⥤ GSp} (f : X ⟶ Y) : Prop := ConeFiniteProjDim ((each J (ch (ZMod p))).map f)

structure IsHomologyShift (N : ℕ) (X Y : 𝓘 ⥤ GSp) : Prop where
  low : ∀ i < N, ∀ x, IsZero ((H (ZMod p) i).obj (Y.obj x))
  iso (R : Type) [CommRing R] : IsNilpotent (p : R) → ∀ i j, i + N = j → Nonempty (X ⋙ H R i ≅ Y ⋙ H R j)

variable {p}

lemma tateEqv_def (u : J ⥤ I) {X Y : KSp κ I} (f : X ⟶ Y) :
    TateEqv p u f ↔ IsTateEquivalence p (Functor.whiskerLeft (u ⋙ Prod.sectL I (SingleObj.star κˣ)) f) := Iff.rfl

lemma isEqv_iff_isIso {R : Type} [CommRing R] {X Y : GSp} {f : X ⟶ Y} : IsEqv R f ↔ ∀ i, IsIso ((H R i).map f) :=
  (quasiIso_iff _).trans (forall_congr' fun i => quasiIsoAt_iff_isIso_homologyMap ((ch R).map f) i)

section
variable {X Y Z X' Y' : J ⥤ GSp} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma IsTateEquivalence.of_weakEquiv (h : ∀ j, IsEqv (ZMod p) (f.app j)) : IsTateEquivalence p f := finPd_of_quasiIso h
lemma IsTateEquivalence.of_isIso (f : X ⟶ Y) [IsIso f] : IsTateEquivalence p f := .of_weakEquiv fun _ => isEqv_iff_isIso.2 fun _ => inferInstance
lemma IsTateEquivalence.comp_iff_right (h : IsTateEquivalence p f) : IsTateEquivalence p (f ≫ g) ↔ IsTateEquivalence p g := by
  unfold IsTateEquivalence; rw [Functor.map_comp]; exact ConeFiniteProjDim.comp_iff_right h
lemma IsTateEquivalence.comp_iff_left (h : IsTateEquivalence p g) : IsTateEquivalence p (f ≫ g) ↔ IsTateEquivalence p f := by
  unfold IsTateEquivalence; rw [Functor.map_comp]; exact ConeFiniteProjDim.comp_iff_left h

lemma IsTateEquivalence.iff_of_sq {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (ha : IsTateEquivalence p a) (hb : IsTateEquivalence p b) (w : f ≫ b = a ≫ f') : IsTateEquivalence p f ↔ IsTateEquivalence p f' := by
  rw [← hb.comp_iff_left, w, ha.comp_iff_right]

lemma IsTateEquivalence.iff_of_iso {F G : 𝓘 ⥤ J ⥤ GSp} (e : F ≅ G) {A B : 𝓘} (f : A ⟶ B) : IsTateEquivalence p (F.map f) ↔ IsTateEquivalence p (G.map f) :=
  IsTateEquivalence.iff_of_sq (.of_isIso _) (.of_isIso _) (e.hom.naturality f)

lemma IsTateEquivalence.iff_of_eqv {F G : GSp ⥤ GSp} (η : F ⟶ G) (f : X ⟶ Y) (hX : ∀ j, IsEqv (ZMod p) (η.app (X.obj j)))
    (hY : ∀ j, IsEqv (ZMod p) (η.app (Y.obj j))) : IsTateEquivalence p (Functor.whiskerRight f F) ↔ IsTateEquivalence p (Functor.whiskerRight f G) :=
  IsTateEquivalence.iff_of_sq (a := Functor.whiskerLeft X η) (b := Functor.whiskerLeft Y η) (.of_weakEquiv hX) (.of_weakEquiv hY)
    (NatTrans.ext (funext fun _ => η.naturality _))
end

attribute [local irreducible] H IsTateEquivalence IsEqv

namespace IsHomologyShift
variable {N M : ℕ} {X Y Z : 𝓘 ⥤ GSp}

lemma trans (h : IsHomologyShift p N X Y) (h' : IsHomologyShift p M Y Z) : IsHomologyShift p (N + M) X Z where
  low i hi x := by
    by_cases c : i < M
    · exact h'.low i c x
    · obtain ⟨e⟩ := h'.iso (ZMod p) (by simp) (i - M) i (by omega)
      exact (h.low (i - M) (by omega) x).of_iso (e.app x).symm
  iso R _ hR i j e := ⟨(h.iso R hR i _ rfl).some ≪≫ (h'.iso R hR _ j (by omega)).some⟩

lemma res (h : IsHomologyShift p N X Y) (u : 𝓙 ⥤ 𝓘) : IsHomologyShift p N (u ⋙ X) (u ⋙ Y) :=
  ⟨fun i hi _ => h.low i hi _, fun R _ hR i j e => ⟨Functor.isoWhiskerLeft u (h.iso R hR i j e).some⟩⟩

lemma symm (h : IsHomologyShift p 0 X Y) : IsHomologyShift p 0 Y X := ⟨nofun, fun R _ hR i j e => ⟨(h.iso R hR j i e.symm).some.symm⟩⟩

lemma of_iso (e : X ≅ Y) : IsHomologyShift p 0 X Y := ⟨nofun, by rintro R _ _ i _ rfl; exact ⟨Functor.isoWhiskerRight e _⟩⟩

lemma of_eqv [Fact p.Prime] (f : X ⟶ Y) (h : ∀ x, IsEqv (ZMod p) (f.app x)) : IsHomologyShift p 0 X Y := by
  refine ⟨nofun, ?_⟩
  rintro R _ hR i _ rfl
  have : IsIso (Functor.whiskerRight f (H R i)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun x => isEqv_iff_isIso.1 ((h x).of_nilpotent R hR) i
  exact ⟨asIso (Functor.whiskerRight f (H R i))⟩

lemma isZero_iff (h : IsHomologyShift p N X Y) (i j : ℕ) (e : i + N = j) (x : 𝓘) :
    IsZero ((H (ZMod p) i).obj (X.obj x)) ↔ IsZero ((H (ZMod p) j).obj (Y.obj x)) :=
  ((h.iso (ZMod p) (by simp) i j e).some.app x).isZero_iff

lemma inRange {X Y : I ⥤ GSp} (h : IsHomologyShift p N X Y) {a b a' b' : ℕ} (r : InRange p X a b) (ha : a' ≤ a + N) (hb : b + N ≤ b') :
    InRange p Y a' b' := fun i hi x => by
  by_cases c : i < N
  · exact h.low i c x
  · exact (h.isZero_iff (i - N) i (by omega) x).1 (r _ (by omega) x)

lemma inRange' {X Y : I ⥤ GSp} (h : IsHomologyShift p N X Y) {a b a' b' : ℕ} (r : InRange p Y a' b') (ha : a + N ≤ a') (hb : b' ≤ b + N) :
    InRange p X a b := fun i hi x => (h.isZero_iff i _ rfl x).2 (r _ (by omega) x)

lemma add_of_iso {R : Type} [CommRing R] {F G : 𝓘 ⥤ ModuleCat.{0} R} (e : F ≅ G) {x : 𝓘} (a b c : x ⟶ x)
    (h : F.map a + F.map b = F.map c) : G.map a + G.map b = G.map c := by
  rw [← cancel_epi (e.hom.app x), Preadditive.comp_add]
  simp only [← e.hom.naturality, ← h, Preadditive.add_comp]

lemma isMod_iff {X Y : KSp κ I} (h : IsHomologyShift p N X Y) : IsMod p X ↔ IsMod p Y := by
  refine ⟨fun ⟨A, d, hd⟩ => ⟨fun i n a b c e => ?_, d + N, fun n hn x => ?_⟩,
    fun ⟨A, d, hd⟩ => ⟨fun i n a b c e => ?_, d, fun n hn x => ?_⟩⟩
  · by_cases l : n < N
    · exact (h.low n l _).eq_of_src _ _
    · exact add_of_iso (h.iso (ZMod p) (by simp) (n - N) n (by omega)).some (x := (i, .star _)) (𝟙 i, a) (𝟙 i, b) (𝟙 i, c) (A i _ a b c e)
  · exact (h.isZero_iff (n - N) n (by omega) x).1 (hd _ (by omega) x)
  · exact add_of_iso (h.iso (ZMod p) (by simp) n _ rfl).some.symm (x := (i, .star _)) (𝟙 i, a) (𝟙 i, b) (𝟙 i, c) (A i _ a b c e)
  · exact (h.isZero_iff n _ rfl x).2 (hd _ (by omega) x)
end IsHomologyShift

lemma scal_restriction_obj (u : J ⥤ I) (X : KSp κ I) (j : J) (a : κˣ) : scal ((scalarDiagramRestriction κ u).obj X) j a = scal X (u.obj j) a :=
  congrArg (fun f => X.map (X := (u.obj j, .star _)) (Y := (u.obj j, .star _)) (f, a)) (u.map_id j)

lemma isMod_restriction (u : J ⥤ I) {X : KSp κ I} (h : IsMod p X) : IsMod p ((scalarDiagramRestriction κ u).obj X) :=
  ⟨fun j n a b c e => by simp only [scal_restriction_obj]; exact h.add _ n a b c e, h.bounded.imp fun _ hd n hn _ => hd n hn _⟩

lemma isMod_of_restriction_of_surjective (u : J ⥤ I) (hu : Function.Surjective u.obj) {X : KSp κ I} (h : IsMod p ((scalarDiagramRestriction κ u).obj X)) : IsMod p X := by
  refine ⟨hu.forall.2 fun j n a b c e => ?_, h.bounded.imp fun _ hd n hn => Prod.forall.2 <| hu.forall.2 fun j s => hd n hn (j, s)⟩
  have := h.add j n a b c e
  simp only [scal_restriction_obj] at this
  exact this

section
variable {α β : Type} {u : α → J ⥤ I} {v : β → J ⥤ I'} {X Y Z : KSp κ I}

lemma link (hX : IsMod p X) (hY : IsMod p Y) (f : X ⟶ Y) (h : ∀ a, TateEqv p (u a) f) : Linked p u X Y := .rel _ _ ⟨hX, hY, f, h⟩
lemma link_symm (h : Linked p u X Y) : Linked p u Y X := Relation.EqvGen.symm _ _ h
lemma link_trans (h : Linked p u X Y) (h' : Linked p u Y Z) : Linked p u X Z := Relation.EqvGen.trans _ _ _ h h'

lemma link_of_iso (hX : IsMod p X) (e : X ≅ Y) : Linked p u X Y :=
  link hX ((IsHomologyShift.of_iso e).isMod_iff.1 hX) e.hom fun _ => (tateEqv_def _ _).2 (.of_isIso _)

lemma link_map (F : KSp κ I ⥤ KSp κ I') (hm : ∀ X, IsMod p X → IsMod p (F.obj X))
    (ht : ∀ X Y (f : X ⟶ Y), IsMod p X → IsMod p Y → (∀ a, TateEqv p (u a) f) → ∀ b, TateEqv p (v b) (F.map f))
    (h : Linked p u X Y) : Linked p v (F.obj X) (F.obj Y) := by
  induction h with
  | rel X Y h =>
    obtain ⟨hX, hY, f, h⟩ := h
    exact link (hm X hX) (hm Y hY) _ (ht X Y f hX hY h)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ h => exact link_symm h
  | trans _ _ _ _ _ h h' => exact link_trans h h'
end

variable (p) in
structure Mover (N : ℕ) (F : GSp ⥤ GSp) : Prop where
  sh : IsHomologyShift p N (𝟭 GSp) F
  te {C : Type} [Group C] {X Y : SingleObj C ⥤ GSp} (f : X ⟶ Y) : Nat.card C = p → IsTateEquivalence p f → IsTateEquivalence p (Functor.whiskerRight f F)

namespace Mover
variable {N M : ℕ} {F G : GSp ⥤ GSp}

lemma id : Mover p 0 (𝟭 GSp) := ⟨.of_iso (.refl _), fun _ _ h => h⟩

lemma comp (h : Mover p N F) (h' : Mover p M G) : Mover p (N + M) (F ⋙ G) :=
  ⟨h.sh.trans (h'.sh.res F), fun f c t => h'.te _ c (h.te f c t)⟩

lemma of_eqv [Fact p.Prime] (h : Mover p N F) (η : F ⟶ G) (e : ∀ X, IsEqv (ZMod p) (η.app X)) : Mover p N G :=
  ⟨h.sh.trans (.of_eqv η e), fun f c t => (IsTateEquivalence.iff_of_eqv η f (fun _ => e _) fun _ => e _).1 (h.te f c t)⟩

lemma isMod (h : Mover p N F) {X : KSp κ I} (hX : IsMod p X) : IsMod p (X ⋙ F) := (h.sh.res X).isMod_iff.1 hX

lemma linked (h : Mover p N F) {C α : Type} [Group C] (c : Nat.card C = p) {u : α → SingleObj C ⥤ I} {X Y : KSp κ I}
    (l : Linked p u X Y) : Linked p u (X ⋙ F) (Y ⋙ F) :=
  link_map (each _ F) (fun _ => h.isMod) (fun _ _ _ _ _ t a => (tateEqv_def _ _).2 (h.te _ c ((tateEqv_def _ _).1 (t a)))) l
end Mover

section
variable {G : Type} [Group G] (Φ : GSp × SingleObj G ⥤ GSp)

def tw (q : I ⥤ SingleObj G) : (I ⥤ GSp) ⥤ I ⥤ GSp :=
  Prod.sectL (I ⥤ GSp) q ⋙ prodFunctorToFunctorProd _ _ _ ⋙ each I Φ

abbrev twistAlong (q : I ⥤ SingleObj G) : KSp κ I ⥤ KSp κ I := tw Φ (CategoryTheory.Prod.fst _ _ ⋙ q)

abbrev und : GSp ⥤ GSp := Prod.sectL GSp (SingleObj.star G) ⋙ Φ

lemma singleObj_functor_ext {q q' : I ⥤ SingleObj G} (h : ∀ i j (f : i ⟶ j), (q.map f : G) = q'.map f) : q = q' :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (h i j f)

lemma tw_triv (q : I ⥤ SingleObj G) (h : ∀ i j (f : i ⟶ j), q.map f = (1 : G)) : tw Φ q = each I (und Φ) := by
  obtain rfl : q = (Functor.const I).obj (.star G) := singleObj_functor_ext h
  rfl

lemma restriction_twistAlong (q : I ⥤ SingleObj G) (u : J ⥤ I) (X : KSp κ I) :
    (scalarDiagramRestriction κ u).obj ((twistAlong Φ q).obj X) = (twistAlong Φ (u ⋙ q)).obj ((scalarDiagramRestriction κ u).obj X) := rfl

variable {Φ} {N : ℕ} (h : Mover p N (und Φ)) (q : I ⥤ SingleObj G)
include h

lemma Mover.sh_tw (u : J ⥤ I) (hu : ∀ i j (f : i ⟶ j), q.map (u.map f) = (1 : G)) (X : KSp κ I) :
    IsHomologyShift p N ((scalarDiagramRestriction κ u).obj X) ((scalarDiagramRestriction κ u).obj ((twistAlong Φ q).obj X)) := by
  rw [restriction_twistAlong, twistAlong, tw_triv Φ (CategoryTheory.Prod.fst J (SingleObj κˣ) ⋙ u ⋙ q) fun _ _ f => hu _ _ f.1]
  exact h.sh.res ((scalarDiagramRestriction κ u).obj X)

lemma Mover.isMod_tw {X : KSp κ I} (hX : IsMod p X) : IsMod p ((twistAlong Φ q).obj X) :=
  isMod_of_restriction_of_surjective (Discrete.functor fun i : I => i) (fun i => ⟨⟨i⟩, rfl⟩) <|
    (h.sh_tw q _ (by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl : i = j⟩⟩; exact q.map_id i) X).isMod_iff.1 (isMod_restriction _ hX)

lemma Mover.linked_tw {C α : Type} [Group C] (c : Nat.card C = p) {u : α → SingleObj C ⥤ I}
    (hu : ∀ a i j (f : i ⟶ j), q.map ((u a).map f) = (1 : G)) {X Y : KSp κ I} (l : Linked p u X Y) :
    Linked p u ((twistAlong Φ q).obj X) ((twistAlong Φ q).obj Y) :=
  link_map _ (fun _ => h.isMod_tw q) (fun _ _ f _ _ t a => (tateEqv_def _ _).2 <|
    (IsTateEquivalence.iff_of_iso (eqToIso (tw_triv Φ (u a ⋙ q) (hu a))) (Functor.whiskerLeft (u a ⋙ Prod.sectL I (SingleObj.star κˣ)) f)).2
      (h.te _ c ((tateEqv_def _ _).1 (t a)))) l
end

end ArtinAllFields.GammaSpaceModel.Lim
