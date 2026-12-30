import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Moore
variable {R : Type} [CommRing R] {J : Type} (l : Filter J) (X : J → GSp) (o : ∀ j n K, ((X j).obj n).obj K)

def piRes {I : Type} (u : I → J) : (pi J).obj X ⟶ (pi I).obj fun i => X (u i) where
  app _ := { app _ := ↾fun x i => x (u i), naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

structure Large where
  s : Set J
  mem : s ∈ l

instance : Preorder (Large l) := .lift fun s => OrderDual.toDual s.s
instance : Nonempty (Large l) := ⟨⟨_, l.univ_mem⟩⟩
instance : IsDirectedOrder (Large l) := ⟨fun s t => ⟨⟨_, l.inter_mem s.2 t.2⟩, fun _ => And.left, fun _ => And.right⟩⟩

def piDiagram : Large l ⥤ GSp where
  obj s := (pi s.s).obj fun j => X j
  map {s _} f := piRes (fun j : s.s => X j) (Set.inclusion f.le)
  map_id _ := rfl
  map_comp _ _ := rfl

open scoped Classical in
def germ (s : Large l) (n K) (x : ∀ j : s.s, ((X j).obj n).obj K) : l.Product fun j => ((X j).obj n).obj K :=
  _root_.Quotient.mk _ fun j => if h : j ∈ s.s then x ⟨j, h⟩ else o j n K

def piCocone : Cocone (piDiagram l X) where
  pt := (rprod l).obj X
  ι.app s :=
    { app n :=
        { app K := ↾(germ l X o s n K)
          naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => _root_.Quotient.sound (Filter.mem_of_superset s.2 fun j h => by
              simp only [Set.mem_ofPred_eq, dif_pos h]; rfl) }
      naturality _ _ θ := GammaSet₂.hom_ext fun K _ => _root_.Quotient.sound (Filter.mem_of_superset s.2 fun j h => by
              simp only [Set.mem_ofPred_eq, dif_pos h]; rfl) }
  ι.naturality s t f := GSp.hom_ext fun _ _ _ => _root_.Quotient.sound (Filter.mem_of_superset t.2 fun j h => by
    simp only [Set.mem_ofPred_eq, dif_pos h, dif_pos (show j ∈ s.s from f.le h)]; rfl)

lemma piRes_ι (s : Large l) : piRes X (Subtype.val : s.s → J) ≫ (piCocone l X o).ι.app s = (toReducedProduct l).app X :=
  GSp.hom_ext fun _ _ _ => _root_.Quotient.sound (Filter.mem_of_superset s.2 fun _ h => dif_pos h)

def piColimit : IsColimit (piCocone l X o) :=
  evaluationJointlyReflectsColimits _ fun n => evaluationJointlyReflectsColimits _ fun K => Types.FilteredColimit.isColimitOf' _ _
    (by rintro ⟨x⟩; exact ⟨⟨_, l.univ_mem⟩, fun j => x j.1, congrArg (fun t => (t.app n).app K x) (piRes_ι l X o ⟨_, l.univ_mem⟩).symm⟩)
    fun s x y h => ⟨⟨_, l.inter_mem s.2 (_root_.Quotient.exact h)⟩, homOfLE fun _ => And.left,
      funext fun j => ((dif_pos j.2.1).symm.trans j.2.2).trans (dif_pos j.2.1)⟩

include o in
theorem map_rprod (F : GSp ⥤ ModuleCat.{0} R) [PreservesFilteredColimitsOfSize.{0, 0} F]
    (h : ∀ (I : Type) (u : I → J), Bijective fun x i => F.map (piProj (fun i => X (u i)) i) x) :
    Surjective (F.map ((toReducedProduct l).app X)) ∧ ∀ x, F.map ((toReducedProduct l).app X) x = 0 ↔ ∀ᶠ j in l, F.map (piProj X j) x = 0 := by
  classical
  have hc := isColimitOfPreserves (forget _) (isColimitOfPreserves F (piColimit l X o))
  have mm {A B C : GSp} (f : A ⟶ B) (g : B ⟶ C) {e} (w : f ≫ g = e) x : F.map g (F.map f x) = F.map e x := by simp [← w]
  have key (s : Set J) x y : F.map (piRes X (Subtype.val : s → J)) x = y ↔ ∀ j : s, F.map (piProj X j) x = F.map (piProj (fun j : s => X j) j) y :=
    (h s Subtype.val).1.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun j => (mm _ _ (e := piProj X j) rfl x).congr_left))
  have e s := mm _ _ (piRes_ι l X o s)
  refine ⟨fun y => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨s, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc y
    obtain ⟨x, hx⟩ := (h J fun j => j).2 fun j => if h : j ∈ s.s then F.map (piProj (fun j : s.s => X j) ⟨j, h⟩) y else 0
    exact ⟨x, (e s x).symm.trans (congrArg _ ((key s.s x y).2 fun j => (congrFun hx j).trans (dif_pos j.2)))⟩
  · let s : Large l := ⟨_, l.univ_mem⟩
    obtain ⟨t, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := s) _ _).1
      ((e s x).trans (hx.trans (map_zero (F.map ((piCocone l X o).ι.app s)).hom).symm))
    have := (key t.s x 0).1 ((mm (piRes X (Subtype.val : s.s → J)) ((piDiagram l X).map f) rfl x).symm.trans
      (hf.trans (map_zero (F.map ((piDiagram l X).map f)).hom)))
    exact Filter.mem_of_superset t.2 fun j hj => (this ⟨j, hj⟩).trans (map_zero _)
  · exact (e ⟨_, hx⟩ x).symm.trans ((congrArg _ ((key {j | F.map (piProj X j) x = 0} x 0).2 fun j => j.2.trans (map_zero _).symm)).trans (map_zero _))

end ArtinAllFields.GammaSpaceModel.Moore
