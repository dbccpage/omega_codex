import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.AdjoiningGenerators
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FibrantReplacement
open FinPt

section
variable (G : SimplicialGammaGroup) (m : SimplexCategoryᵒᵖ)

abbrev biObj (K L : FinPt) : Dat :=
  ⟨(G.obj m).obj K, {c : Cell G m K L // c.s ∉ (∂Δ[c.n]).obj m}, fun c g => g = 1 ∧ c.1.c.Triv⟩

def bi : FinPt × FinPt ⥤ Dat where
  obj K := biObj G m K.1 K.2
  map f := ⟨(G.obj m).map f.1, fun c => ⟨⟨c.1.n, c.1.s, c.1.c.map f.1 f.2⟩, c.2⟩,
    fun _ _ h => ⟨(congrArg _ h.1).trans (map_one _), h.2.map _ _⟩⟩
  map_id K := Dat.hom_ext ((G.obj m).map_id K.1) fun c => Subtype.ext (congrArg (Cell.mk c.1.n c.1.s) c.1.c.map_id)
  map_comp f g := Dat.hom_ext ((G.obj m).map_comp f.1 g.1) fun c =>
    Subtype.ext (congrArg (Cell.mk c.1.n c.1.s) (c.1.c.map_comp f.1 f.2 g.1 g.2))

def biToStep : Functor.diag _ ⋙ bi G m ⟶ step₁ G m where
  app _ := ⟨𝟙 _, fun c => c.1, fun _ _ h => .inr h⟩
  naturality _ _ _ := rfl

lemma bijective_biToStep (K) : Function.Bijective (Dat.map ((biToStep G m).app K)) := by
  classical
  let a : (biObj G m K K).P →* (stepObj G m K).P := Dat.map ((biToStep G m).app K)
  have ha (c) : a ((biObj G m K K).gen c) = (stepObj G m K).gen c.1 := Dat.map_gen _ _
  let b : (stepObj G m K).P →* (biObj G m K K).P := (stepObj G m K).lift (biObj G m K K).inl
    (fun c => if h : c.s ∈ (∂Δ[c.n]).obj m then (biObj G m K K).inl ((G.obj m).map (fld K) (c.c.x m ⟨c.s, h⟩))
      else (biObj G m K K).gen ⟨c, h⟩) (by
      rintro c _ (⟨h, rfl⟩ | ⟨rfl, h⟩)
      · exact dif_pos h
      · split_ifs with h'
        · rw [h, map_one]
        · exact (biObj G m K K).gen_eq ⟨rfl, h⟩)
  have h1 : b.comp a = .id _ := Dat.ext _ (fun _ => rfl) fun c => by
    rw [MonoidHom.comp_apply, ha, Dat.lift_gen]
    exact dif_neg c.2
  have h2 : a.comp b = .id _ := Dat.ext _ (fun _ => rfl) fun c => by
    rw [MonoidHom.comp_apply, Dat.lift_gen]
    split_ifs with h
    · exact ((stepObj G m K).gen_eq (.inl ⟨h, rfl⟩)).symm
    · exact ha _
  exact (a.toMulEquiv b h1 h2).bijective

theorem isEqv_toStep (R : Type) [CommRing R] : IsEqv R (disc.map ((ofGrp.map (toStep.app G)).app m)) := by
  let i : CategoryTheory.Prod.fst FinPt FinPt ⋙ G.obj m ⋙ forget GrpCat ⟶ bi G m ⋙ Dat.grp ⋙ forget GrpCat :=
    { app K := ↾(biObj G m K.1 K.2).inl, naturality _ _ _ := rfl }
  have h := isEqv_of_bifunctor R i
    (fun K => (isIso_iff_bijective _).2 ⟨(biObj G m K nil).inl_injective fun _ _ h => h.1,
      (biObj G m K nil).inl_surjective fun c => ⟨rfl, c.1.c.triv_l⟩⟩)
    (fun K => (isIso_iff_bijective _).2 ⟨(biObj G m nil K).inl_injective fun _ _ h => h.1,
      (biObj G m nil K).inl_surjective fun c => ⟨rfl, c.1.c.triv_r⟩⟩)
  let e := Functor.whiskerRight (biToStep G m) (Dat.grp ⋙ forget GrpCat)
  have : IsIso e := (NatTrans.isIso_iff_isIso_app _).2 fun K => (isIso_iff_bijective _).2 (bijective_biToStep G m K)
  have h' := eqv_comp h (eqv_iso (disc.map e))
  rw [← Functor.map_comp] at h'
  exact h'
end

def Red (G : SimplicialGammaGroup) : Prop := ∀ m (x : (G.obj m).obj nil), x = 1

variable {G G' : SimplicialGammaGroup} {K L M : FinPt} {S : SSet.{0}}

lemma Red.null (h : Red G) (m x) : (G.obj m).map (null K L) x = 1 := by
  rw [← FibrantReplacement.null_comp (FinPt.null nil L), ← mm, h m ((G.obj m).map _ x), map_one]

lemma Red.step (h : Red G) : Red (step.obj G) := fun m x => by
  obtain ⟨y, rfl⟩ := (stepObj G m nil).inl_surjective (fun c => .inr ⟨rfl, c.c.triv_l⟩) x
  rw [h m y]; exact map_one _

lemma free_nil (X : GammaSet₂) (x : (freeObj X nil).P) : x = 1 := by
  have : null nil nil = 𝟙 _ := FinPt.hom_ext fun k => k.elim
  obtain ⟨y, rfl⟩ := (freeObj X nil).inl_surjective (fun c => ⟨c, by rw [this, X.map_id]; rfl⟩) x
  exact map_one (freeObj X nil).inl

def IsSimplicialFamily (x : ∀ m, S.obj m → (G.obj m).obj K) : Prop := ∀ m m' (θ : m ⟶ m') s, x m' (S.map θ s) = (G.map θ).app _ (x m s)

def IsSimplicialFamily.hom {x : ∀ m, S.obj m → (G.obj m).obj K} (h : IsSimplicialFamily x) : S ⟶ (level K).obj (ofGrp.obj G) where
  app m := ↾(x m)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ (h _ _ θ)

def ev (f : S ⟶ (level K).obj (ofGrp.obj G)) (m) (s : S.obj m) : (G.obj m).obj K := f.app m s

lemma ev_map (f : S ⟶ (level K).obj (ofGrp.obj G)) (m m') (θ : m ⟶ m') (s) :
    ev f m' (S.map θ s) = (G.map θ).app _ (ev f m s) := ConcreteCategory.congr_hom (f.naturality θ) s

def ret (G : FinPt ⥤ GrpCat.{0}) (x : G.obj (wedge K L)) : G.obj (wedge K L) :=
  x / (G.map (il K L) (G.map (prl K L) x) * G.map (ir K L) (G.map (prr K L) x))

lemma nat_ret {G G' : FinPt ⥤ GrpCat.{0}} (φ : G ⟶ G') (x : G.obj (wedge K L)) : φ.app _ (ret G x) = ret G' (φ.app _ x) := by
  simp only [ret, map_div, map_mul, nat]
lemma Red.map_prl_ret_eq_one (h : Red G) (m x) : (G.obj m).map (prl K L) (ret _ x) = 1 := by
  rw [ret, map_div, map_mul, mm _ (il K L), mm _ (ir K L), wedgeInl_projLeft, wedgeInr_projLeft, h.null, mid, mul_one, div_self']
lemma Red.map_projRight_retraction_eq_one (h : Red G) (m x) : (G.obj m).map (prr K L) (ret _ x) = 1 := by
  rw [ret, map_div, map_mul, mm _ (il K L), mm _ (ir K L), wedgeInl_projRight, wedgeInr_projRight, h.null, mid, one_mul, div_self']

def Kills (φ : G ⟶ G') : Prop := ∀ n K (x : (∂Δ[n] : SSet.{0}) ⟶ (level (wedge K K)).obj (ofGrp.obj G)),
  ∃ y : Δ[n] ⟶ (level K).obj (ofGrp.obj G'), ∀ m (s : (∂Δ[n] : SSet.{0}).obj m),
    ev y m s.1 = (φ.app m).app _ ((G.obj m).map (fld K) (ret _ (ev x m s)))

lemma Kills.comp {G'' : SimplicialGammaGroup} {φ : G ⟶ G'} (h : Kills φ) (ψ : G' ⟶ G'') : Kills (φ ≫ ψ) := fun n K x => by
  obtain ⟨y, hy⟩ := h n K x
  exact ⟨y ≫ (level K).map (ofGrp.map ψ), fun m s => congrArg ((ψ.app m).app K) (hy m s)⟩

lemma Red.kills (h : Red G) : Kills (G := G) (toStep.app G) := fun n K x => by
  let c : CrossEffectMap G ∂Δ[n] K K := ⟨fun m s => ret _ (ev x m s), fun _ _ _ _ => by rw [ev_map, nat_ret],
    fun _ _ => h.map_prl_ret_eq_one _ _, fun _ _ => h.map_projRight_retraction_eq_one _ _⟩
  have : IsSimplicialFamily (S := Δ[n]) (G := FibrantReplacement.step.obj G) (K := K) fun m s => (stepObj G m K).gen ⟨n, s, c⟩ := fun m m' θ s =>
    (Dat.map_gen (((step₂ G).map θ).app K) ⟨n, s, c⟩).symm
  exact ⟨this.hom, fun m s => (stepObj G m K).gen_eq (x := ⟨n, s.1, c⟩) (.inl ⟨s.2, rfl⟩)⟩

lemma Red.special (h : Red G) (hk : Kills (𝟙 G)) : Special (ofGrp.obj G) := by
  refine ⟨fun m => ⟨⟨⟨(1 : (G.obj m).obj nil)⟩, h m⟩⟩, fun K L n => ⟨fun {x g} sq => ?_⟩⟩
  obtain ⟨y, hy⟩ := hk n (wedge K L) (x ≫ (levelMap (wedgeMap₂ (il K L) (ir K L))).app _)
  let a : Δ[n] ⟶ (level K).obj (ofGrp.obj G) := g ≫ CartesianMonoidalCategory.fst _ _
  let b : Δ[n] ⟶ (level L).obj (ofGrp.obj G) := g ≫ CartesianMonoidalCategory.snd _ _
  have ha (m) (s : (∂Δ[n] : SSet.{0}).obj m) : (G.obj m).map (prl K L) (ev x m s) = ev a m s.1 :=
    by have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) s; exact congrArg _root_.Prod.fst this
  have hb (m) (s : (∂Δ[n] : SSet.{0}).obj m) : (G.obj m).map (prr K L) (ev x m s) = ev b m s.1 :=
    by have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) s; exact congrArg _root_.Prod.snd this
  have hy' (m) (s : (∂Δ[n] : SSet.{0}).obj m) : ev y m s.1 = ret _ (ev x m s) := by
    refine (hy m s).trans ?_
    show (G.obj m).map (fld _) (ret _ ((G.obj m).map (wedgeMap₂ (il K L) (ir K L)) (ev x m s))) = _
    have : wedgeMap₂ (il K L) (ir K L) ≫ fld _ = 𝟙 _ := wedge_hom_ext rfl rfl
    simp only [ret, map_div, map_mul, mm, this, mid, wmap_comp_prl, wmap_comp_prr, Category.assoc, il_comp_wedgeDesc, ir_comp_wedgeDesc, Category.comp_id]
  let z (m s) := ret _ (ev y m s) * ((G.obj m).map (il K L) (ev a m s) * (G.obj m).map (ir K L) (ev b m s))
  have hz : IsSimplicialFamily z := fun m m' θ s => by simp only [z, ev_map, map_mul, nat_ret, nat]
  refine ⟨⟨⟨hz.hom, ?_, ?_⟩⟩⟩ <;> refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_)
  · show z m s.1 = ev x m s
    simp only [z]
    rw [hy', ← ha, ← hb, ret, h.map_prl_ret_eq_one, h.map_projRight_retraction_eq_one, map_one, map_one, mul_one, div_one, ret, div_mul_cancel]
  · refine _root_.Prod.ext ?_ ?_
    · show (G.obj m).map (prl K L) (z m s) = ev a m s
      simp only [z, map_mul, h.map_prl_ret_eq_one, mm, wedgeInl_projLeft, wedgeInr_projLeft, mid, h.null, mul_one, one_mul]
    · show (G.obj m).map (prr K L) (z m s) = ev b m s
      simp only [z, map_mul, h.map_projRight_retraction_eq_one, mm, wedgeInl_projRight, wedgeInr_projRight, mid, h.null, one_mul]

local instance hasSeqColimits : HasColimitsOfShape ℕ GrpCat.{0} :=
  ⟨fun F => ⟨⟨⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit.{0, 0} F⟩⟩⟩⟩

lemma special_colimit {F : ℕ ⥤ SimplicialGammaGroup} {c : Cocone F} (hc : IsColimit c) (hr : ∀ k, Red (F.obj k))
    (hk : ∀ k, Kills (F.map (homOfLE (Nat.le_add_right k 1)))) : Special (ofGrp.obj c.pt) := by
  have hl (K) := isColimitOfPreserves (level K) (isColimitOfPreserves ofGrp hc)
  refine Red.special (fun m x => ?_) fun n K x => ?_
  · obtain ⟨k, y, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves ((evaluation _ _).obj m) (hl nil)) x
    rw [hr k m y]
    exact map_one (((c.ι.app k).app m).app nil).hom
  · obtain ⟨k, x, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit.{0} (hl (wedge K K)) x
    have := (hk k).comp (c.ι.app (k + 1))
    rw [c.w] at this
    obtain ⟨y, hy⟩ := this n K x
    refine ⟨y, fun m s => (hy m s).trans ?_⟩
    exact (nat ((c.ι.app k).app m) _ _).trans (congrArg _ (nat_ret ((c.ι.app k).app m) _))

lemma isEqv_colimit (R : Type) [CommRing R] {F : ℕ ⥤ GSp} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ k, IsEqv R (F.map (homOfLE (Nat.le_add_right k 1)))) : IsEqv R (c.ι.app 0) := by
  have h' (k) : IsEqv R (F.map (homOfLE (Nat.zero_le k))) := by
    induction k with
    | zero => exact eqv_iso (F.map (𝟙 0))
    | succ k ih =>
      have := eqv_comp ih (h k)
      rwa [← F.map_comp] at this
  refine eqv_iff.2 fun i => ?_
  have : (F ⋙ H R i).IsEventuallyConstantFrom 0 := fun k _ => eqv_iff.1 (h' k) i
  exact this.isIso_ι_of_isColimit (isColimitOfPreserves (H R i) hc)

def TermEqv (φ : G ⟶ G') : Prop := ∀ m, IsEqv ℤ (disc.map ((ofGrp.map φ).app m))

lemma termEqv_colimit {F : ℕ ⥤ SimplicialGammaGroup} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ k, TermEqv (F.map (homOfLE (Nat.le_add_right k 1)))) : TermEqv (c.ι.app 0) := fun m => by
  have h' := isColimitOfPreserves disc (isColimitOfPreserves ((evaluation _ _).obj m) (isColimitOfPreserves ofGrp hc))
  have := isEqv_colimit ℤ h' fun k => h k m
  exact this

lemma exists_iterate {A C : Type*} [Category* A] [Category* C] [HasColimitsOfShape ℕ C] (B : A ⥤ C) {T : C ⥤ C} (u : 𝟭 C ⟶ T)
    (r : C → Prop) (P W : MorphismProperty C) (h0 : ∀ X, r (B.obj X)) (hT : ∀ G, r G → r (T.obj G) ∧ P (u.app G))
    (h : ∀ (F : ℕ ⥤ C) (c : Cocone F), IsColimit c → (∀ k, r (F.obj k)) → (∀ k, P (F.map (homOfLE (Nat.le_add_right k 1)))) →
      W (c.ι.app 0)) : ∃ (Q : A ⥤ C) (η : B ⟶ Q), ∀ X, W (η.app X) := by
  let tw (k : ℕ) : A ⥤ C := Nat.rec B (fun _ F => F ⋙ T) k
  have hr (X) (k : ℕ) : r ((tw k).obj X) := Nat.rec (h0 X) (fun _ h => (hT _ h).1) k
  let t (k) : tw k ⟶ tw (k + 1) := Functor.whiskerLeft (tw k) u
  let F : ℕ ⥤ A ⥤ C := Functor.ofSequence t
  refine ⟨colimit F, colimit.ι F 0, fun X => ?_⟩
  have hc := isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit F)
  have e (k) : (F ⋙ (evaluation _ _).obj X).map (homOfLE (Nat.le_add_right k 1)) = u.app ((tw k).obj X) :=
    NatTrans.congr_app (Functor.ofSequence_map_homOfLE_succ t k) X
  exact h _ _ hc (hr X) fun k => by rw [e]; exact (hT _ (hr X k)).2

theorem exists_special : ∃ (Q : GSp ⥤ SimplicialGammaGroup) (η : freeGrp ⟶ Q), ∀ X, Special (ofGrp.obj (Q.obj X)) ∧ TermEqv (η.app X) :=
  exists_iterate freeGrp toStep Red (fun _ _ f => Kills f ∧ TermEqv f) (fun _ G f => Special (ofGrp.obj G) ∧ TermEqv f)
    (fun X m => free_nil (X.obj m)) (fun G h => ⟨h.step, h.kills, fun m => isEqv_toStep G m ℤ⟩)
    fun _ _ hc hr h => ⟨special_colimit hc hr fun k => (h k).1, termEqv_colimit hc fun k => (h k).2⟩

end ArtinAllFields.GammaSpaceModel.FibrantReplacement
