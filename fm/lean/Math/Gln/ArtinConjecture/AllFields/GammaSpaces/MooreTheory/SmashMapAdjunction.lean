import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.SuspensionCounit
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
namespace Moore
open CartesianMonoidalCategory
variable {B : SSet.{0}} (A : B.Subcomplex) {X : GSp} {G : SimplicialGammaGroup}

def curry (f : cst.obj B ⊗ X ⟶ ofGrp.obj G) (h : cst.map A.ι ▷ X ≫ f = toUnit _ ≫ one G) : X ⟶ ofGrp.obj ((mapGrp A).obj G) where
  app m :=
    { app K := ↾fun x => Maps.ofHom (G := (groupLevel K).obj G)
        (lift (snd _ B) (fst _ _ ≫ (SSet.yonedaEquiv (X := (level K).obj X) (n := m.unop)).symm x) ≫ (level K).map f)
        fun k b hb => congrArg (fun t => (t.app k).app K (⟨b.2, hb⟩, (X.map b.1.down.op).app K x)) h
      naturality K L u := ConcreteCategory.hom_ext _ _ fun x => by
       refine Maps.ext fun k b => ?_
       exact (congrArg (fun y => (f.app k).app L (b.2, y)) (ConcreteCategory.congr_hom ((X.map b.1.down.op).naturality u) x)).trans
          (types_congr_hom ((f.app k).naturality u) (b.2, (X.map b.1.down.op).app K x)) }
  naturality _ _ θ := GammaSet₂.hom_ext fun K x => Maps.ext fun k b =>
    congrArg (fun t : X.obj _ ⟶ X.obj k => (f.app k).app K (b.2, t.app K x)) (X.map_comp θ b.1.down.op).symm

lemma curry_eval (f : cst.obj B ⊗ X ⟶ ofGrp.obj G) (h) : cst.obj B ◁ curry A f h ≫ mapEval A G = f :=
  GSp.hom_ext fun m K x => congrArg (fun t : X.obj m ⟶ X.obj m => (f.app m).app K (x.1, t.app K x.2)) (X.map_id m)

lemma eval_ext {f g : X ⟶ ofGrp.obj ((mapGrp A).obj G)} (h : cst.obj B ◁ f ≫ mapEval A G = cst.obj B ◁ g ≫ mapEval A G) : f = g := by
  refine GSp.hom_ext fun m K x => Maps.ext fun k b => ?_
  have e (f : X ⟶ ofGrp.obj ((mapGrp A).obj G)) : ((cst.obj B ◁ f ≫ mapEval A G).app k).app K (b.2, (X.map b.1.down.op).app K x) =
      ((f.app m).app K x).1 k b := (congrArg (fun t => (NatTrans.app t K x).1 k (sx (𝟙 _), b.2)) (f.naturality b.1.down.op)).trans
    (congrArg (fun α => ((f.app m).app K x).1 k (sx α, b.2)) (Category.id_comp b.1.down))
  rw [← e, ← e, h]

theorem bijective_counit (X : GSp) (hG : Reduced (ofGrp.obj G)) :
    Function.Bijective fun f : X ⟶ ofGrp.obj ((mapGrp A).obj G) => (smashPair A.ι).map f ≫ (mapCounit A).app G := by
  have pt (z : 𝟙_ GSp ⟶ ofGrp.obj G) : z = one G := GSp.hom_ext fun n K _ =>
    (ConcreteCategory.congr_hom ((z.app n).naturality (FinPt.null .nil K)) PUnit.unit).trans
      ((congrArg ((G.obj n).map (FinPt.null .nil K)) (reduced_iff.1 hG n _)).trans (map_one _))
  refine ⟨fun f g h => eval_ext A ((map_counit A G f).1.symm.trans ((congrArg (_ ≫ ·) h).trans (map_counit A G g).1)),
    fun u : pushout (cst.map A.ι ▷ X) (toUnit _) ⟶ _ => ?_⟩
  exact ⟨curry A (pushout.inl _ _ ≫ u) (by rw [pushout.condition_assoc, pt (_ ≫ u)]),
    pushout.hom_ext ((map_counit A G _).1.trans (curry_eval A _ _)) ((pt _).trans (pt _).symm)⟩

lemma exists_unit {C : Type*} [Category* C] {S Ω Q : C ⥤ C} (ε : Ω ⋙ S ⟶ Q) (q : 𝟭 C ⟶ Q)
    (h : ∀ X Y, Function.Bijective fun f : X ⟶ Ω.obj Y => S.map f ≫ ε.app Y) :
    ∃ η : 𝟭 C ⟶ S ⋙ Ω, ∀ X, S.map (η.app X) ≫ ε.app (S.obj X) = q.app (S.obj X) := by
  choose η e using fun X => (h X (S.obj X)).2 (q.app (S.obj X))
  have e X : S.map (η X) ≫ ε.app (S.obj X) = q.app (S.obj X) := e X
  refine ⟨⟨η, fun X Y f => (h _ _).1 ?_⟩, e⟩
  have := ε.naturality (S.map f)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc] at this ⊢
  rw [this]
  exact (S.map f ≫= e Y).trans ((q.naturality (S.map f)).trans (((e X).symm =≫ _).trans (Category.assoc _ _ _)))

end Moore
end ArtinAllFields.GammaSpaceModel
