import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

abbrev SimplicialGroup : Type 1 := SimplicialObject GrpCat.{0}
abbrev SimplicialGroup.toSSet : SimplicialGroup ⥤ SSet.{0} := (Functor.whiskeringRight _ _ _).obj (forget GrpCat)
abbrev groupLevel (K : FinPt) : SimplicialGammaGroup ⥤ SimplicialGroup := (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj K)

def Fill (X : SSet.{0}) (n : ℕ) : Prop := ∀ x : (∂Δ[n] : SSet.{0}) ⟶ X, ∃ y, (SSet.boundary n).ι ≫ y = x

namespace Moore
variable {G G' : SimplicialGroup} {n : ℕ}

def IsCycle : G.obj (op ⦋n⦌) → Prop :=
  Nat.casesOn (motive := fun n => G.obj (op ⦋n⦌) → Prop) n (fun _ => True) fun _ x => ∀ i, G.δ i x = 1

@[simp] lemma isCycle_zero (x : G.obj (op ⦋0⦌)) : IsCycle x := trivial
lemma isCycle_succ {x : G.obj (op ⦋n + 1⦌)} : IsCycle x ↔ ∀ i, G.δ i x = 1 := Iff.rfl

def Bounds (y : G.obj (op ⦋n + 1⦌)) (x : G.obj (op ⦋n⦌)) : Prop := G.δ 0 y = x ∧ ∀ i : Fin (n + 1), G.δ i.succ y = 1

def ExactAt (G : SimplicialGroup) (n : ℕ) : Prop := ∀ x : G.obj (op ⦋n⦌), IsCycle x → ∃ y, Bounds y x

def KerExactAt (f : G ⟶ G') (n : ℕ) : Prop := ∀ x : G.obj (op ⦋n⦌), f.app _ x = 1 → IsCycle x → ∃ y, f.app _ y = 1 ∧ Bounds y x

def one (G : SimplicialGammaGroup) : 𝟙_ GSp ⟶ ofGrp.obj G where
  app n := { app K := ↾fun _ => (1 : (G.obj n).obj K)
             naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => (map_one ((G.obj n).map f).hom).symm }
  naturality _ _ θ := GammaSet₂.hom_ext fun K _ => (map_one ((G.map θ).app K).hom).symm

@[reassoc (attr := simp)] lemma one_comp {G G' : SimplicialGammaGroup} (f : G ⟶ G') : one G ≫ ofGrp.map f = one G' :=
  GSp.hom_ext fun n K _ => map_one ((f.app n).app K).hom

lemma hom_ext {G G' : SimplicialGammaGroup} {f g : G ⟶ G'} (h : ∀ n K x, (f.app n).app K x = (g.app n).app K x) : f = g :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun K => GrpCat.ext (h n K)))
end Moore

variable {B B' : SSet.{0}}

def Maps (A : B.Subcomplex) (G : SimplicialGroup) : Subgroup (∀ k, B.obj k → G.obj k) where
  carrier := {φ | (∀ k l (θ : k ⟶ l) b, φ l (B.map θ b) = G.map θ (φ k b)) ∧ ∀ k, ∀ b ∈ A.obj k, φ k b = 1}
  one_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ _ => rfl⟩
  mul_mem' h h' := ⟨fun _ _ _ _ => by simp [h.1, h'.1], fun k b hb => by simp [h.2 k b hb, h'.2 k b hb]⟩
  inv_mem' h := ⟨fun _ _ _ _ => by simp [h.1], fun k b hb => by simp [h.2 k b hb]⟩

namespace Maps
variable {A : B.Subcomplex} {A' : B'.Subcomplex} {G G' : SimplicialGroup}

lemma ext {φ ψ : Maps A G} (h : ∀ k b, φ.1 k b = ψ.1 k b) : φ = ψ := Subtype.ext (funext₂ h)

def toHom (φ : Maps A G) : B ⟶ SimplicialGroup.toSSet.obj G where
  app k := ↾(φ.1 k)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ (φ.2.1 _ _ θ)

def ofHom (φ : B ⟶ SimplicialGroup.toSSet.obj G) (h : ∀ k, ∀ b ∈ A.obj k, φ.app k b = (1 : G.obj k)) : Maps A G :=
  ⟨fun k b => φ.app k b, fun _ _ θ b => ConcreteCategory.congr_hom (φ.naturality θ) b, h⟩

def comap (f : B' ⟶ B) (h : ∀ k, ∀ b ∈ A'.obj k, f.app k b ∈ A.obj k) : Maps A G →* Maps A' G where
  toFun φ := ⟨fun k b => φ.1 k (f.app k b), fun _ _ θ b =>
    (congrArg (φ.1 _) (ConcreteCategory.congr_hom (f.naturality θ) b)).trans (φ.2.1 _ _ θ _), fun k b hb => φ.2.2 k _ (h k b hb)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def map (g : G ⟶ G') : Maps A G →* Maps A G' where
  toFun φ := ⟨fun k b => g.app k (φ.1 k b), fun _ _ θ b =>
    (congrArg (g.app _) (φ.2.1 _ _ θ b)).trans (ConcreteCategory.congr_hom (g.naturality θ) _),
    fun k b hb => (congrArg (g.app k) (φ.2.2 k b hb)).trans (map_one _)⟩
  map_one' := ext fun k _ => map_one (g.app k).hom
  map_mul' _ _ := ext fun k _ => map_mul (g.app k).hom _ _
end Maps

def mappingSimplicialGroup (A : B.Subcomplex) : SimplicialGroup ⥤ SimplicialGroup where
  obj G :=
    { obj m := .of (Maps (A.preimage (CartesianMonoidalCategory.snd (SSet.stdSimplex.obj m.unop) B)) G)
      map θ := GrpCat.ofHom (Maps.comap (SSet.stdSimplex.map θ.unop ▷ B) fun _ _ h => h)
      map_id _ := by with_unfolding_all rfl
      map_comp _ _ := rfl }
  map g := { app _ := GrpCat.ofHom (Maps.map g), naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def mapGrp (A : B.Subcomplex) : SimplicialGammaGroup ⥤ SimplicialGammaGroup :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight FinPt _ _).obj (mappingSimplicialGroup A) ⋙ flipFunctor _ _ _

def mapGrpRes {A : B.Subcomplex} {A' : B'.Subcomplex} (f : B' ⟶ B) (h : ∀ k, ∀ b ∈ A'.obj k, f.app k b ∈ A.obj k) :
    mapGrp A ⟶ mapGrp A' where
  app G :=
    { app m := { app K := GrpCat.ofHom (Maps.comap (G := (groupLevel K).obj G) (SSet.stdSimplex.obj m.unop ◁ f) fun k b hb => h k b.2 hb)
                 naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

def mapEval (A : B.Subcomplex) (G : SimplicialGammaGroup) : cst.obj B ⊗ ofGrp.obj ((mapGrp A).obj G) ⟶ ofGrp.obj G where
  app m := { app _ := ↾fun x => x.2.1 m (SSet.stdSimplex.objEquiv.symm (𝟙 _), x.1), naturality _ _ _ := rfl }
  naturality m _ θ := GammaSet₂.hom_ext fun _ x => by
    with_unfolding_all exact x.2.2.1 _ _ θ (SSet.stdSimplex.objEquiv.symm (𝟙 m.unop), x.1)

lemma mapEval_w (A : B.Subcomplex) (G : SimplicialGammaGroup) :
    cst.map A.ι ▷ _ ≫ mapEval A G = CartesianMonoidalCategory.toUnit _ ≫ Moore.one G :=
  GSp.hom_ext fun m _ x => x.2.2.2 m (_, x.1.1) x.1.2

def mapCounit (A : B.Subcomplex) : mapGrp A ⋙ ofGrp ⋙ smashPair A.ι ⟶ ofGrp where
  app G := pushout.desc (mapEval A G) (Moore.one G) (mapEval_w A G)
  naturality G G' f := pushout.hom_ext
    ((pushout.inl_desc_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans <|
      (show _ = mapEval A G ≫ ofGrp.map f from rfl).trans (pushout.inl_desc_assoc _ _ _ _).symm)
    ((pushout.inr_desc_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans <|
      (Moore.one_comp f).symm.trans (pushout.inr_desc_assoc _ _ _ _).symm)

abbrev loop (n : ℕ) : SimplicialGammaGroup ⥤ SimplicialGammaGroup := mapGrp (SSet.boundary n)
abbrev loopCounit (n : ℕ) : loop n ⋙ ofGrp ⋙ susp n ⟶ ofGrp := mapCounit (SSet.boundary n)

end ArtinAllFields.GammaSpaceModel
