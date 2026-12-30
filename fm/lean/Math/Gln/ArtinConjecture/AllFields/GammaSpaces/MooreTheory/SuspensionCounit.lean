import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.TotalComplex
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.ConnectedComponents
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.FreeGroup
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
namespace Moore
open CartesianMonoidalCategory
variable {R : Type} [CommRing R] {X Y Z : GSp}

lemma eqv_comp_left {f : X ⟶ Y} (h : IsEqv R f) (g : Y ⟶ Z) : IsEqv R (f ≫ g) ↔ IsEqv R g := by
  unfold IsEqv at *; rw [Functor.map_comp, quasiIso_iff_comp_left]
lemma eqv_comp_right (f : X ⟶ Y) {g : Y ⟶ Z} (h : IsEqv R g) : IsEqv R (f ≫ g) ↔ IsEqv R f := by
  unfold IsEqv at *; rw [Functor.map_comp, quasiIso_iff_comp_right]
lemma eqv_iso (f : X ⟶ Y) [IsIso f] : IsEqv R f := by unfold IsEqv; infer_instance
lemma eqv_bijective (f : X ⟶ Y) (h : ∀ n K, Function.Bijective ((f.app n).app K)) : IsEqv R f :=
  have : IsIso f := by simpa only [NatTrans.isIso_iff_isIso_app, isIso_iff_bijective] using h
  eqv_iso f

lemma acyclic_of_eqv {f : X ⟶ Y} (h : IsEqv R f) (hY : Acyclic R Y) : Acyclic R X := fun i =>
  have := (ModuleCat.mono_iff_injective _).2 ((isEqv_iff_bijective f).1 h i).1
  (hY i).of_mono ((H R i).map f)

lemma acyclic_unit : Acyclic R (𝟙_ GSp) := acyclic_cst R (𝟙_ SSet)

lemma eqv_of_acyclic (f : X ⟶ Y) (hX : Acyclic R X) (hY : Acyclic R Y) : IsEqv R f :=
  (isEqv_iff_bijective f).2 fun i => (ConcreteCategory.isIso_iff_bijective _).1 ((hX i).isIso (hY i) _)

lemma acyclic_tensor (B : SSet.{0}) (h : Acyclic R X) : Acyclic R (cst.obj B ⊗ X) :=
  acyclic_of_eqv ((eqv_of_acyclic (toUnit X) h acyclic_unit).cst_tensor R B) (acyclic_of_eqv (eqv_iso (ρ_ _).hom) (acyclic_cst R B))

lemma Contr.acyclic {G : SimplicialGammaGroup} (h : Contr G) : Acyclic R (ofGrp.obj G) :=
  acyclic_of_eqv (isEqv_of_level R (toUnit _) fun K => quasiIso_of_lift R ((lift_boundary_iff (toOne ((groupLevel K).obj G))).2
    ⟨fun _ _ => ⟨1, rfl⟩, fun n x _ hx => (h K n x hx).imp fun _ h => ⟨rfl, h⟩⟩)) acyclic_unit

namespace IsShortExactGammaGroups
variable {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g)
include h

lemma w : ofGrp.map f ≫ ofGrp.map g = toUnit _ ≫ one C := GSp.hom_ext fun n K x => (h.exact n K _).2 ⟨x, rfl⟩

lemma eqv : IsEqv R (pushout.desc _ _ h.w) :=
  FibrantReplacement.isEqv_of_exact' R f g (reduced_iff.2 h.red) h.inj h.surj (fun n K => Subgroup.ext (h.exact n K)) _ (pushout.inl_desc _ _ _)

lemma tri (S : SSet.{0}) : Tri R (cst.obj S ◁ ofGrp.map f) (cst.obj S ◁ ofGrp.map g) (cst.obj S ◁ (toUnit _ ≫ one C)) := by
  have s : IsPushout (cst.obj S ◁ ofGrp.map f) (cst.obj S ◁ ofGrp.map f ≫ cst.obj S ◁ toUnit _) (cst.obj S ◁ pushout.inl _ _)
    (cst.obj S ◁ pushout.inr _ _) := (IsPushout.of_hasPushout (ofGrp.map f) (toUnit _)).map (tensorLeft (cst.obj S))
  have := (isEqv_iff_tri _ s (acyclic_tensor S acyclic_unit) _).1 (h.eqv.cst_tensor R S)
  simpa only [← MonoidalCategory.whiskerLeft_comp, pushout.inl_desc, pushout.inr_desc] using this
end IsShortExactGammaGroups

lemma eqv_star {n : ℕ} (A : (Δ[n] : SSet.{0}).Subcomplex) (h0 : ∀ k, SSet.stdSimplex.const n 0 k ∈ A.obj k)
    (h : ∀ k (α β : k ⟶ ⦋n⦌), sx α ∈ A.obj _ → (∀ i, β.toOrderHom i = 0 ∨ β.toOrderHom i = α.toOrderHom i) → sx β ∈ A.obj _) (X : GSp) :
    IsEqv R (cst.map (toUnit A.toSSet) ▷ X) := by
  let s : 𝟙_ SSet ⟶ A.toSSet := { app k := ↾fun _ => ⟨_, h0 k⟩, naturality _ _ _ := rfl }
  have T : SimplicialObjectHomotopy (toUnit _ ≫ s) (𝟙 _) :=
    { h k α := ↾fun x => ⟨sx (SimplexCategory.Hom.mk ⟨fun i => bif α i then x.1.down.toOrderHom i else 0, fun i j e => by
          cases hi : α i
          · simp [hi]
          · simpa [hi, Bool.le_iff_imp.1 (α.monotone e) hi] using x.1.down.toOrderHom.monotone e⟩),
        h _ x.1.down _ x.2 fun i => by
          change (bif α i then _ else _) = _ ∨ (bif α i then _ else _) = _
          cases α i
          exacts [.inl rfl, .inr rfl]⟩
      nat _ _ := rfl
      h₀ _ := rfl
      h₁ _ := by with_unfolding_all rfl }
  let F := each SimplexCategoryᵒᵖ (ModuleCat.free R)
  have T' : SimplicialObjectHomotopy (F.map (toUnit _ ≫ s)) (F.map (𝟙 _)) := T.whisker (ModuleCat.free R)
  rw [F.map_comp, F.map_id] at T'
  exact isEqv_cst_map R _ X (SimplicialObjectHomotopy.quasiIso (f := F.map (toUnit _)) (F.map s) ((F.map_comp _ _).symm.trans (F.map_id (𝟙_ SSet))) (.inl T'))

lemma eqv_horn (n : ℕ) (X : GSp) : IsEqv R (cst.map (SSet.horn (n + 1) 0).ι ▷ X) := by
  rw [← eqv_comp_right _ (isEqv_simplex R _ X), whiskerRight_snd, ← whiskerRight_snd (cst.map (toUnit _)),
    eqv_comp_right _ (eqv_bijective (snd (cst.obj (𝟙_ SSet)) X) fun _ _ => (Equiv.punitProd _).bijective)]
  refine eqv_star (SSet.horn (n + 1) 0)
    (fun k => mem_horn.2 ⟨1, one_ne_zero, fun _ => (zero_ne_one : (0 : Fin (n + 2)) ≠ 1)⟩) (fun k α β hα e => ?_) X
  obtain ⟨j, h0, hj⟩ := mem_horn.1 hα
  exact mem_horn.2 ⟨j, h0, fun i => (e i).elim (· ▸ h0.symm) (· ▸ hj i)⟩

def bdToHorn (n : ℕ) : (SSet.boundary.{0} n).toSSet ⟶ (SSet.horn (n + 1) 0).toSSet where
  app _ := ↾fun x => ⟨_, (δ_mem_horn' x.1).2 x.2⟩
  naturality _ _ _ := rfl

lemma isPushout_bd (n : ℕ) : IsPushout (SSet.boundary.{0} n).ι (bdToHorn n) (SSet.boundary.ι 0) (SSet.Subcomplex.homOfLE (horn_le n)) := by
  refine .of_forall_isPushout_app fun k => Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ h => Subtype.ext h.1, ?_⟩) (Set.eq_univ_of_forall fun x => ?_) fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h :)
  · rintro x ⟨y, hy⟩ e
    obtain rfl : _ = y := congrArg Subtype.val e
    exact ⟨⟨x, (δ_mem_horn' x).1 hy⟩, rfl, rfl⟩
  · exact ((mem_bd_succ' x.1).1 x.2).symm.imp (fun ⟨b, h⟩ => ⟨b, Subtype.ext h⟩) fun h => ⟨⟨_, h⟩, rfl⟩

lemma mono_of_inj {f : X ⟶ Y} (h : ∀ n K, Function.Injective ((f.app n).app K)) : Mono f := by
  simpa only [NatTrans.mono_iff_mono_app, mono_iff_injective] using h

lemma mono_ι {B : SSet.{0}} (A : B.Subcomplex) (X : GSp) : Mono (cst.map A.ι ▷ X) :=
  mono_of_inj fun n K => (Subtype.val_injective (p := (· ∈ A.obj n))).prodMap (Function.injective_id (α := (X.obj n).obj K))

lemma eqv_desc_iff {f : X ⟶ Y} (u : pushout f (toUnit X) ⟶ Z) {e z} (he : pushout.inl _ _ ≫ u = e) (hz : pushout.inr _ _ ≫ u = z) :
    IsEqv R u ↔ Tri R f e (toUnit _ ≫ z) := he ▸ hz ▸ isEqv_iff_tri (toUnit Y) (IsPushout.of_hasPushout f (toUnit X)) acyclic_unit u

lemma map_counit {B : SSet.{0}} (A : B.Subcomplex) (G : SimplicialGammaGroup) (f : X ⟶ ofGrp.obj ((mapGrp A).obj G)) :
    pushout.inl _ _ ≫ (smashPair A.ι).map f ≫ (mapCounit A).app G = cst.obj B ◁ f ≫ mapEval A G ∧
    pushout.inr _ _ ≫ (smashPair A.ι).map f ≫ (mapCounit A).app G = one G :=
  ⟨(pushout.inl_desc_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)),
    (pushout.inr_desc_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <| (Category.id_comp _).trans (pushout.inr_desc _ _ _)⟩

theorem eqv_counit_zero (G : SimplicialGammaGroup) : IsEqv R ((loopCounit 0).app G) := by
  have := mono_ι (SSet.boundary 0) (ofGrp.obj ((loop 0).obj G))
  have e k (x : (SSet.boundary.{0} 0).toSSet.obj k) : False := by obtain ⟨x, h⟩ := x; simp at h
  have h := (isEqv_pushout R (IsPushout.of_hasPushout (cst.map (SSet.boundary 0).ι ▷ ofGrp.obj ((loop 0).obj G)) (toUnit _))).2.1
    (eqv_of_acyclic _ (acyclic_of_eqv (eqv_bijective (fst _ _) fun k _ => ⟨fun x => (e k x.1).elim, fun x => (e k x).elim⟩) (acyclic_cst R _)) acyclic_unit)
  refine (eqv_comp_left h (pushout.desc _ _ (mapEval_w _ G))).1 ?_
  rw [pushout.inl_desc, show mapEval _ G = snd _ _ ≫ ofGrp.map (loopZero G) from
    GSp.hom_ext fun m _ x => congrArg (fun b => x.2.1 m (sx (𝟙 _), b)) (pt_eq _ _)]
  exact (eqv_comp_left (isEqv_simplex R 0 _) _).2 (eqv_iso _)

lemma tri_step' {F E C G : SimplicialGammaGroup} {f : F ⟶ E} {g : E ⟶ C} (hg : IsShortExactGammaGroups f g) (hE : Contr E) (n : ℕ) (e : cst.obj Δ[n] ⊗ ofGrp.obj C ⟶ ofGrp.obj G)
    (e' : cst.obj Δ[n + 1] ⊗ ofGrp.obj E ⟶ ofGrp.obj G) (h1 : cst.map (SSet.horn (n + 1) 0).ι ▷ _ ≫ e' = toUnit _ ≫ one G)
    (h2 : cst.map (SSet.stdSimplex.δ 0) ▷ _ ≫ e' = _ ◁ ofGrp.map g ≫ e) (h4 : _ ◁ (toUnit (ofGrp.obj E) ≫ one C) ≫ e = toUnit _ ≫ one G)
    (h6 : cst.map (SSet.boundary n).ι ▷ _ ≫ e = toUnit _ ≫ one G) (h : Tri R (cst.map (SSet.boundary n).ι ▷ _) e (toUnit _ ≫ one G)) :
    Tri R (cst.map (SSet.boundary (n + 1)).ι ▷ _) (_ ◁ ofGrp.map f ≫ e') (toUnit _ ≫ one G) :=
  let T := (cst ⋙ curriedTensor GSp).flip
  tri_step (T.map (ofGrp.map f)) (fun B => mono_of_inj fun k K => (Function.injective_id (α := B.obj k)).prodMap (hg.inj k K))
    (T.map (ofGrp.map g)) (T.map (toUnit _ ≫ one C)) hg.tri (fun B => acyclic_tensor B hE.acyclic) (SSet.boundary (n + 1)).ι (isPushout_bd n).w
    (((isPushout_bd n).map cst).map (tensorRight (ofGrp.obj F))) (mono_ι _ _) (mono_ι (SSet.horn (n + 1) 0) _) (mono_ι (SSet.horn (n + 1) 0) _)
    (eqv_horn n _) (eqv_horn n _) e (toUnit _ ≫ one G) e' (toUnit _ ≫ one G) h1 h2 rfl h4 (fun B => congrArg (cst.obj B ◁ ·) hg.w)
    (mono_ι _ _) (mono_ι _ _) h6 h

theorem eqv_counit_succ {G C : SimplicialGammaGroup} {n : ℕ} {g : path G n ⟶ C} {i : C ⟶ (loop n).obj G} (e : g ≫ i = pathOut G n) (hg : IsShortExactGammaGroups (pathIn G n) g)
    (h : IsEqv R ((susp n).map (ofGrp.map i) ≫ (loopCounit n).app G)) : IsEqv R ((loopCounit (n + 1)).app G) := by
  have h := (eqv_desc_iff _ (map_counit _ G (ofGrp.map i)).1 (map_counit _ G (ofGrp.map i)).2).1 h
  refine (eqv_desc_iff (pushout.desc _ _ (mapEval_w _ G)) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)).2
    (tri_step' hg (contr_path G n) n (cst.obj Δ[n] ◁ ofGrp.map i ≫ mapEval _ G) (mapEval _ G) (mapEval_w _ G) ?_ ?_
      (congrArg (_ ◁ ofGrp.map i ≫ ·) (mapEval_w (SSet.boundary n) G)) h)
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.map_comp, e]; rfl
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, one_comp]; rfl

end Moore
end ArtinAllFields.GammaSpaceModel
