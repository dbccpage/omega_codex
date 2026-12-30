import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.Moore
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.HornFilling
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
namespace Moore
section
variable {G G' : SimplicialGroup} {n : ℕ} {B B' : SSet.{0}}

section
variable (u : B' ⟶ B) (hu : ∀ k, Function.Injective (u.app k)) (A C : B.Subcomplex)
  (hC : ∀ k b, b ∈ C.obj k ↔ b ∈ A.obj k ∨ ∃ b', u.app k b' = b) {A' : B'.Subcomplex} (φ : Maps A' G)
  (hφ : ∀ k b, u.app k b ∈ A.obj k → φ.1 k b = 1)
include hu hC hφ

lemma ext_lift (f : G ⟶ G') [HasLiftingProperty C.ι (SimplicialGroup.toSSet.map f)] (hf : Maps.map f φ = 1) :
    ∃ ψ : Maps A G, Maps.map f ψ = 1 ∧ ∀ k b, ψ.1 k (u.app k b) = φ.1 k b := by
  obtain ⟨ψ, hψ⟩ := exists_ext u hu A C (fun k b => (hC k b).1) ⟨φ.1, φ.2.1, hφ⟩
  have h1 : Maps.map f ψ = 1 := Maps.ext (by
    rintro k ⟨b, hb⟩
    change f.app k (ψ.1 k ⟨b, hb⟩) = 1
    rcases (hC k b).1 hb with h | ⟨b, rfl⟩
    · rw [ψ.2.2 k ⟨b, hb⟩ h, map_one]
    · rw [hψ]; exact congrArg (fun t : Maps A' G' => t.1 k b) hf)
  have sq : CommSq (Maps.toHom ψ) C.ι (SimplicialGroup.toSSet.map f) (Maps.toHom (1 : Maps ⊥ G')) := ⟨congrArg Maps.toHom h1⟩
  have e k b h : sq.lift.app k b = ψ.1 k ⟨b, h⟩ := congrArg (fun t => t.app k ⟨b, h⟩) sq.fac_left
  exact ⟨Maps.ofHom sq.lift fun k b hb => (e k b ((hC k b).2 (.inl hb))).trans (ψ.2.2 _ _ hb),
    Maps.ext fun k b => congrArg (fun t => t.app k b) sq.fac_right, fun k b => (e k _ ((hC k _).2 (.inr ⟨b, rfl⟩))).trans (hψ _ _ _)⟩
end

def toOne (G : SimplicialGroup) : G ⟶ (Functor.const _).obj (GrpCat.of PUnit) where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := rfl

lemma lift_anodyne (f : G ⟶ G') (hf : ∀ n, Function.Surjective (f.app n)) {i : B' ⟶ B} (hi : SSet.anodyneExtensions i) :
    HasLiftingProperty i (SimplicialGroup.toSSet.map f) := hi _ fun _ _ _ h => by
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact lift_horn f hf n i

lemma trivOn_mappingSimplicialGroup_iff {A : B.Subcomplex} {S : (Δ[n] : SSet.{0}).Subcomplex} (φ : ((mappingSimplicialGroup A).obj G).obj (op ⦋n⦌)) :
    TrivOn S φ ↔ ∀ k, ∀ a ∈ S.obj k, ∀ b, φ.1 k (a, b) = 1 := by
  refine ⟨fun h k a ha b => ?_, fun h k α hα => Maps.ext fun l x => h l _ (S.map x.1.down.op hα) x.2⟩
  have := congrArg (fun t : ((mappingSimplicialGroup A).obj G).obj k => t.1 k (sx (𝟙 _), b)) (h _ a.down ha)
  with_unfolding_all exact this

lemma mem_union {S : B.Subcomplex} {T : B'.Subcomplex} {k} {a b} : (a, b) ∈ (S.unionProd T).obj k ↔ a ∈ S.obj k ∨ b ∈ T.obj k :=
  ⟨fun h => h.symm.imp And.left And.right, fun h => h.symm.imp (⟨trivial, ·⟩) (⟨·, trivial⟩)⟩

lemma δ_inj (n : ℕ) (k) : Function.Injective ((SSet.stdSimplex.{0}.δ (0 : Fin (n + 2))).app k) := (mono_iff_injective _).1 inferInstance

lemma kerExactAt_mappingSimplicialGroup_map (A : B.Subcomplex) (f : G ⟶ G') (h : HasLiftingProperty ((SSet.boundary (n + 1)).unionProd A).ι (SimplicialGroup.toSSet.map f)) :
    KerExactAt ((mappingSimplicialGroup A).map f) n := by
  intro φ hf hφ
  rw [isCycle_iff, trivOn_mappingSimplicialGroup_iff] at hφ
  obtain ⟨ψ, h1, h2⟩ := ext_lift (SSet.stdSimplex.δ (0 : Fin (n + 2)) ▷ B) (fun k => (δ_inj n k).prodMap Function.injective_id)
    ((SSet.horn (n + 1) 0).unionProd A) ((SSet.boundary (n + 1)).unionProd A) (by
      rintro k ⟨a, b⟩
      rw [mem_union, mem_union, mem_bd_succ', or_right_comm]
      exact or_congr Iff.rfl ⟨fun ⟨c, h⟩ => ⟨(c, b), Prod.ext h rfl⟩, fun ⟨c, h⟩ => ⟨c.1, congrArg Prod.fst h⟩⟩) φ
    (fun k x hx => (mem_union.1 hx).elim (fun h => hφ k x.1 ((δ_mem_horn' _).1 h) x.2) (φ.2.2 k x)) f hf
  exact ⟨⟨ψ.1, ψ.2.1, fun k x hx => ψ.2.2 k x (mem_union.2 (.inr hx))⟩, Subtype.ext (congrArg Subtype.val h1 :),
    bounds_iff.2 ⟨Maps.ext h2, (trivOn_mappingSimplicialGroup_iff _).2 fun k a ha b => ψ.2.2 k _ (mem_union.2 (.inl ha))⟩⟩

lemma exactAt_mappingSimplicialGroup (A : B.Subcomplex) (hA : SSet.anodyneExtensions A.ι) (G : SimplicialGroup) (n : ℕ) : ExactAt ((mappingSimplicialGroup A).obj G) n := fun x hx =>
  (kerExactAt_mappingSimplicialGroup_map A (toOne G) (lift_anodyne _ (fun _ _ => ⟨1, rfl⟩) (SSet.anodyneExtensions_unionProd_ι _ _ hA)) x rfl hx).imp
    fun _ => And.right

lemma surjective_maps (A : B.Subcomplex) (f : G ⟶ G') (h : HasLiftingProperty A.ι (SimplicialGroup.toSSet.map f)) :
    Function.Surjective (Maps.map (A := A) f) := by
  intro φ
  have sq : CommSq (Maps.toHom (1 : Maps ⊥ G)) A.ι (SimplicialGroup.toSSet.map f) (Maps.toHom φ) :=
    ⟨by ext k x; exact (map_one (f.app k).hom).trans (φ.2.2 k x.1 x.2).symm⟩
  exact ⟨Maps.ofHom sq.lift fun k b hb => congrArg (fun t => t.app k ⟨b, hb⟩) sq.fac_left,
    Maps.ext fun k b => congrArg (fun t => t.app k b) sq.fac_right⟩

def sprod (G G' : SimplicialGroup) : SimplicialGroup where
  obj k := .of (G.obj k × G'.obj k)
  map θ := GrpCat.ofHom ((G.map θ).hom.prodMap (G'.map θ).hom)
  map_id _ := by simp only [CategoryTheory.Functor.map_id]; rfl
  map_comp _ _ := by simp only [Functor.map_comp]; rfl
end

variable {G : SimplicialGammaGroup}

def segal (G : SimplicialGammaGroup) (K L : FinPt) : (groupLevel (K.wedge L)).obj G ⟶ sprod ((groupLevel K).obj G) ((groupLevel L).obj G) where
  app k := GrpCat.ofHom (((G.obj k).map (K.prl L)).hom.prod ((G.obj k).map (K.prr L)).hom)
  naturality _ _ θ := GrpCat.ext fun x => Prod.ext (ConcreteCategory.congr_hom ((G.map θ).naturality _).symm x)
    (ConcreteCategory.congr_hom ((G.map θ).naturality _).symm x)

lemma lift_segal (hG : Special (ofGrp.obj G)) (K L : FinPt) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{0} n).ι (SimplicialGroup.toSSet.map (segal G K L)) := hG.lift K L n

lemma reduced_iff : Reduced (ofGrp.obj G) ↔ ∀ n (x : (G.obj n).obj .nil), x = 1 :=
  forall_congr' fun _ => ⟨fun ⟨h⟩ _ => (h.uniq _).trans (h.uniq _).symm, fun h => ⟨⟨⟨_⟩, h⟩⟩⟩

lemma special_iff : Special (ofGrp.obj G) ↔ (∀ n (x : (G.obj n).obj .nil), x = 1) ∧
    ∀ K L, (∀ n, Function.Surjective ((segal G K L).app n)) ∧ ∀ n, KerExactAt (segal G K L) n :=
  ⟨fun h => ⟨reduced_iff.1 h.1, fun K L => (lift_boundary_iff _).1 (lift_segal h K L)⟩,
    fun h => ⟨reduced_iff.2 h.1, fun K L => (lift_boundary_iff _).2 (h.2 K L)⟩⟩

theorem special_mapGrp (hG : Special (ofGrp.obj G)) {B : SSet.{0}} (A : B.Subcomplex) : Special (ofGrp.obj ((mapGrp A).obj G)) := by
  refine special_iff.2 ⟨fun n x => Maps.ext fun k _ => reduced_iff.1 hG.1 k _, fun K L => ⟨?_, ?_⟩⟩
  · rintro n ⟨φ, ψ⟩
    obtain ⟨x, hx⟩ := surjective_maps (A.preimage (CartesianMonoidalCategory.snd (SSet.stdSimplex.obj n.unop) B)) (segal G K L)
      (lift_mono (lift_segal hG K L) _) ⟨fun k b => (φ.1 k b, ψ.1 k b), fun k l θ b => Prod.ext (φ.2.1 k l θ b) (ψ.2.1 k l θ b),
        fun k b h => Prod.ext (φ.2.2 k b h) (ψ.2.2 k b h)⟩
    have e k b := congrFun₂ (congrArg Subtype.val hx) k b
    exact ⟨x, Prod.ext (Maps.ext fun k b => congrArg Prod.fst (e k b)) (Maps.ext fun k b => congrArg Prod.snd (e k b))⟩
  · intro n x hx hc
    obtain ⟨y, hy, hb⟩ := kerExactAt_mappingSimplicialGroup_map A (segal G K L) (lift_mono (lift_segal hG K L) _) x
      (Maps.ext fun k b => Prod.ext (congrArg (fun t => t.1.1 k b) hx) (congrArg (fun t => t.2.1 k b) hx)) hc
    have e k b := congrFun₂ (congrArg Subtype.val hy) k b
    exact ⟨y, Prod.ext (Maps.ext fun k b => congrArg Prod.fst (e k b)) (Maps.ext fun k b => congrArg Prod.snd (e k b)), hb⟩

def Contr (G : SimplicialGammaGroup) : Prop := ∀ K n, ExactAt ((groupLevel K).obj G) n

variable (G) (n : ℕ)

abbrev path : SimplicialGammaGroup := (mapGrp (SSet.horn (n + 1) 0)).obj G
def pathIn : (loop (n + 1)).obj G ⟶ path G n := (mapGrpRes (𝟙 _) fun k _ h => horn_le n k h).app G
def pathOut : path G n ⟶ (loop n).obj G := (mapGrpRes (SSet.stdSimplex.δ 0) fun _ b => (δ_mem_horn' b).2).app G

lemma contr_path : Contr (path G n) := fun K m => exactAt_mappingSimplicialGroup _ (SSet.anodyneExtensions.horn_ι _) ((groupLevel K).obj G) m

lemma pathIn_injective (m K) : Function.Injective (((pathIn G n).app m).app K) := fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

lemma path_exact (m K x) : ((pathOut G n).app m).app K x = 1 ↔ ∃ y, ((pathIn G n).app m).app K y = x := by
  constructor
  · refine fun h => ⟨⟨x.1, x.2.1, ?_⟩, rfl⟩
    rintro k ⟨a, b⟩ hb
    rcases (mem_bd_succ' b).1 hb with hb | ⟨b, rfl⟩
    · exact x.2.2 k _ hb
    · exact congrFun₂ (congrArg Subtype.val h) k (a, b)
  · rintro ⟨y, rfl⟩
    exact Maps.ext fun k b => y.2.2 k _ ((mem_bd_succ' _).2 (.inr ⟨b.2, rfl⟩))

lemma path_lift (K : FinPt) (m : ℕ) (y : ((groupLevel K).obj ((loop n).obj G)).obj (op ⦋m + 1⦌)) (hy : TrivOn (SSet.horn (m + 1) 0) y) :
    ∃ x, ((groupLevel K).map (pathOut G n)).app _ x = y := by
  have hy := (trivOn_mappingSimplicialGroup_iff (G := (groupLevel K).obj G) y).1 hy
  have := lift_anodyne (toOne ((groupLevel K).obj G)) (fun _ _ => ⟨1, rfl⟩)
    (SSet.anodyneExtensions_unionProd_ι' (SSet.horn (m + 1) 0) (SSet.boundary (n + 1)) (SSet.anodyneExtensions.horn_ι _))
  obtain ⟨ψ, -, h2⟩ := ext_lift (Δ[m + 1] ◁ SSet.stdSimplex.δ (0 : Fin (n + 2))) (fun k => Function.injective_id.prodMap (δ_inj n k))
    ((SSet.horn (m + 1) 0).unionProd (SSet.horn (n + 1) 0)) ((SSet.horn (m + 1) 0).unionProd (SSet.boundary (n + 1))) (by
      rintro k ⟨a, b⟩
      rw [mem_union, mem_union, mem_bd_succ', ← or_assoc]
      exact or_congr Iff.rfl ⟨fun ⟨c, h⟩ => ⟨(a, c), Prod.ext rfl h⟩, fun ⟨c, h⟩ => ⟨c.2, congrArg Prod.snd h⟩⟩) (G := (groupLevel K).obj G) y
    (fun k x hx => (mem_union.1 hx).elim (fun h => hy k x.1 h x.2) fun h => y.2.2 k x ((δ_mem_horn' _).1 h)) (toOne _) rfl
  exact ⟨⟨ψ.1, ψ.2.1, fun k x hx => ψ.2.2 k x (mem_union.2 (.inr hx))⟩, Maps.ext h2⟩

lemma exactAt_of_path (K : FinPt) (h : Function.Surjective (((pathOut G n).app (op ⦋0⦌)).app K)) : ExactAt ((groupLevel K).obj G) n := by
  intro x hx
  obtain ⟨y, hy⟩ := h (Maps.ofHom (G := (groupLevel K).obj G) (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm x)
    fun k b hb => isCycle_iff.1 hx _ b.2.down hb)
  have e k (α : k ⟶ ⦋n + 1⦌) : ((groupLevel K).obj G).map α.op (y.1 _ (SSet.stdSimplex.const 0 0 _, sx (𝟙 _))) =
      y.1 _ (SSet.stdSimplex.const 0 0 _, sx (α ≫ 𝟙 _)) := (y.2.1 _ _ α.op _).symm
  simp only [Category.comp_id] at e
  refine ⟨_, bounds_iff.2 ⟨(e _ _).trans ?_, fun k α hα => (e k α).trans (y.2.2 _ _ hα)⟩⟩
  have : y.1 _ (SSet.stdSimplex.const 0 0 _, sx (𝟙 _ ≫ SimplexCategory.δ 0)) = ((groupLevel K).obj G).map (𝟙 _) x :=
    congrFun₂ (congrArg Subtype.val hy) _ (SSet.stdSimplex.const 0 0 _, sx (𝟙 _))
  rwa [Category.id_comp, CategoryTheory.Functor.map_id] at this

def loopZero : (loop 0).obj G ⟶ G where
  app m := { app _ := GrpCat.ofHom ⟨⟨fun x => x.1 m (sx (𝟙 _), SSet.stdSimplex.const 0 0 _), rfl⟩, fun _ _ => rfl⟩, naturality _ _ _ := rfl }
  naturality m _ θ := NatTrans.ext (funext fun _ => GrpCat.ext fun x => by
    with_unfolding_all exact x.2.1 _ _ θ (sx (𝟙 m.unop), SSet.stdSimplex.const 0 0 _))

lemma pt_eq {k} (a b : (Δ[0] : SSet.{0}).obj k) : a = b := SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

lemma loopZero_bijective (m K) : Function.Bijective (((loopZero G).app m).app K) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => Maps.ofHom (G := (groupLevel K).obj G)
    (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm x) fun k b hb => by simp at hb, fun x => Maps.ext fun k b => ?_,
    fun x => ConcreteCategory.congr_hom (((groupLevel K).obj G).map_id m) x⟩
  exact (x.2.1 _ _ b.1.down.op _).symm.trans (congrArg (x.1 k) (Prod.ext (congrArg sx (Category.comp_id b.1.down)) (pt_eq _ _)))

instance : IsIso (loopZero G) := by
  simp only [NatTrans.isIso_iff_isIso_app]
  exact fun m K => (ConcreteCategory.isIso_iff_bijective _).2 (loopZero_bijective G m K)

end Moore
end ArtinAllFields.GammaSpaceModel
