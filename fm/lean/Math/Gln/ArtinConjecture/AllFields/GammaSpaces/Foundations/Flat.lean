import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Defs
open CategoryTheory Limits Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace FinPt
@[simp] lemma null_fn (K L : FinPt) (k : K) : (null K L).fn k = none := rfl
@[simp] lemma null_comp {K L M : FinPt} (f : L ⟶ M) : null K L ≫ f = null K M := rfl
@[simp] lemma comp_null {K L M : FinPt} (f : K ⟶ L) : f ≫ null L M = null K M :=
  hom_ext fun k => by cases h : f.fn k <;> simp [h]

lemma exists_gam (K : FinPt) : ∃ n : Gam, Nonempty (Gam.ι.obj n ≅ K) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  exact ⟨n, ⟨show of (Fin n) ≅ K from
    ⟨hom fun k => some (e.symm k), hom fun k => some (e k), hom_ext fun k => by simp, hom_ext fun k => by simp⟩⟩⟩

lemma exists_isPullback {K L M : FinPt} (f : K ⟶ M) (g : L ⟶ M) : ∃ (P : FinPt) (a : P ⟶ K) (b : P ⟶ L), IsPullback a b f g := by
  classical
  let P : FinPt := of {x : Option K × Option L // x.1.bind f.fn = x.2.bind g.fn ∧ x ≠ (none, none)}
  let a : P ⟶ K := hom fun x => x.1.1
  let b : P ⟶ L := hom fun x => x.1.2
  have ex (x : Option K) (y : Option L) (h : x.bind f.fn = y.bind g.fn) : ∃ z : Option P, z.bind a.fn = x ∧ z.bind b.fn = y := by
    by_cases e : (x, y) = (none, none)
    · cases e; exact ⟨none, rfl, rfl⟩
    · exact ⟨some ⟨(x, y), h, e⟩, rfl, rfl⟩
  have un (z w : Option P) (h : z.bind a.fn = w.bind a.fn) (h' : z.bind b.fn = w.bind b.fn) : z = w := by
    rcases z with _ | z <;> rcases w with _ | w
    · rfl
    · exact (w.2.2 (Prod.ext h.symm h'.symm)).elim
    · exact (z.2.2 (Prod.ext h h')).elim
    · exact congrArg some (Subtype.ext (Prod.ext h h'))
  choose z hz hz' using ex
  refine ⟨P, a, b, .of_isLimit (PullbackCone.IsLimit.mk (fst := a) (snd := b) (hom_ext fun x => x.2.1)
    (fun s => hom fun k => z (s.fst.fn k) (s.snd.fn k) (congrArg (·.fn k) s.condition))
    (fun s => hom_ext fun k => hz _ _ _) (fun s => hom_ext fun k => hz' _ _ _) fun s m h h' => hom_ext fun k => ?_)⟩
  exact un _ _ ((congrArg (·.fn k) h).trans (hz _ _ _).symm) ((congrArg (·.fn k) h').trans (hz' _ _ _).symm)
end FinPt

namespace GammaSet₂
variable {X : GammaSet₂}

lemma map_map (X : GammaSet₂) {K L M : FinPt} (f : K ⟶ L) (g : L ⟶ M) (x : X.obj K) : X.map g (X.map f x) = X.map (f ≫ g) x := by simp

def base (X : GammaSet₂) {K : FinPt} (x : X.obj K) : X.obj .nil := X.map (FinPt.null _ _) x
@[simp] lemma base_map (X : GammaSet₂) {K L : FinPt} (f : K ⟶ L) (x : X.obj K) : base X (X.map f x) = base X x := by
  rw [base, map_map, FinPt.comp_null, base]

theorem Flat.exists_span (h : Flat X) {K L : FinPt} (x : X.obj K) (y : X.obj L) (e : base X x = base X y) :
    ∃ (N : FinPt) (z : X.obj N) (a : N ⟶ K) (b : N ⟶ L), X.map a z = x ∧ X.map b z = y := by
  have : PreservesLimitsOfShape WalkingCospan X := h
  obtain ⟨P, a, b, s⟩ := FinPt.exists_isPullback (FinPt.null K .nil) (FinPt.null L .nil)
  obtain ⟨z, h1, h2⟩ := Types.exists_of_isPullback (s.map X) x y e
  exact ⟨P, z, a, b, h1, h2⟩

theorem Flat.exists_eq (h : Flat X) {K L : FinPt} (f g : K ⟶ L) (x : X.obj K) (e : X.map f x = X.map g x) :
    ∃ (N : FinPt) (z : X.obj N) (a : N ⟶ K), X.map a z = x ∧ a ≫ f = a ≫ g := by
  have : PreservesLimitsOfShape WalkingCospan X := h
  obtain ⟨P, a, b, s⟩ := FinPt.exists_isPullback (FinPt.null K .nil) (FinPt.null L .nil)
  obtain ⟨N, c, d, t⟩ := FinPt.exists_isPullback (s.lift (𝟙 K) f (by simp)) (s.lift (𝟙 K) g (by simp))
  obtain ⟨z, h1, -⟩ := Types.exists_of_isPullback (t.map X) x x <|
    Types.ext_of_isPullback (s.map X) (by simp only [map_map, s.lift_fst]) (by simpa only [map_map, s.lift_snd] using e)
  obtain rfl : c = d := by simpa using t.w =≫ a
  exact ⟨N, z, c, h1, by simpa using t.w =≫ b⟩

theorem Flat.of_elements
    (span : ∀ {K L : FinPt} (x : X.obj K) (y : X.obj L), base X x = base X y →
      ∃ (N : FinPt) (z : X.obj N) (a : N ⟶ K) (b : N ⟶ L), X.map a z = x ∧ X.map b z = y)
    (eq : ∀ {K L : FinPt} (f g : K ⟶ L) (x : X.obj K), X.map f x = X.map g x →
      ∃ (N : FinPt) (z : X.obj N) (a : N ⟶ K), X.map a z = x ∧ a ≫ f = a ≫ g) : Flat X := by
  have key {K L M : FinPt} (f : K ⟶ M) (g : L ⟶ M) : PreservesLimit (cospan f g) X := by
    obtain ⟨P, p, q, s⟩ := FinPt.exists_isPullback f g
    refine preservesLimit_of_preserves_limit_cone s.isLimit ((isLimitMapConePullbackConeEquiv X s.w).symm (IsPullback.isLimit ?_))
    refine (Types.isPullback_iff _ _ _ _).2 ⟨(s.toCommSq.map X).w, ?_, fun x y e => ?_⟩
    · rintro u v ⟨h1, h2⟩
      obtain ⟨N, z, a, b, rfl, rfl⟩ := span u v (by simpa using congrArg (base X) h1)
      obtain ⟨N', z, c, rfl, hc⟩ := eq (a ≫ p) (b ≫ p) z (by simpa using h1)
      obtain ⟨N'', z, d, rfl, hd⟩ := eq (c ≫ a ≫ q) (c ≫ b ≫ q) z (by simpa using h2)
      have : d ≫ c ≫ a = d ≫ c ≫ b := s.hom_ext (by simp [hc]) (by simpa using hd)
      simpa using congrArg (X.map · z) this
    · obtain ⟨N, z, a, b, rfl, rfl⟩ := span x y (by simpa using congrArg (base X) e)
      obtain ⟨N', z, c, rfl, hc⟩ := eq (a ≫ f) (b ≫ g) z (by simpa using e)
      exact ⟨X.map (s.lift (c ≫ a) (c ≫ b) (by simpa using hc)) z, by simp only [map_map, s.lift_fst],
        by simp only [map_map, s.lift_snd]⟩
  exact ⟨fun {F} => preservesLimit_of_iso_diagram X (diagramIsoCospan F).symm⟩

theorem Flat.of_iso {Y : GammaSet₂} (h : Flat X) (e : X ≅ Y) : Flat Y :=
  have : PreservesLimitsOfShape WalkingCospan X := h
  preservesLimitsOfShape_of_natIso e

abbrev corep (L : FinPt) : GammaSet₂ := coyoneda.obj (op L)

theorem flat_corep (L : FinPt) : Flat (corep L) := by unfold Flat; infer_instance

def sigmaCorepresentable {J : Type} (L : J → FinPt) : GammaSet₂ where
  obj K := Σ j, L j ⟶ K
  map f := ↾fun x => ⟨x.1, x.2 ≫ f⟩ 
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by simp

theorem flat_sigmaCorepresentable {J : Type} (L : J → FinPt) : Flat (sigmaCorepresentable L) := by
  refine .of_elements ?_ ?_
  · rintro K K' ⟨j, a⟩ ⟨j', b⟩ e
    obtain rfl : j = j' := congrArg Sigma.fst e
    exact ⟨L j, ⟨j, 𝟙 _⟩, a, b, rfl, rfl⟩
  · rintro K K' f g ⟨j, a⟩ e
    exact ⟨L j, ⟨j, 𝟙 _⟩, a, rfl, sigma_mk_injective (β := fun j => L j ⟶ K') e⟩

def part (X : GammaSet₂) (c : X.obj .nil) : GammaSet₂ where
  obj K := {x : X.obj K // base X x = c}
  map f := ↾fun x => ⟨X.map f x.1, (base_map X f _).trans x.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (ConcreteCategory.congr_hom (X.map_id _) x.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (map_map X f g x.1).symm

def partCofan (X : GammaSet₂) : Cofan (part X) := Cofan.mk X fun _ => { app _ := ↾Subtype.val, naturality _ _ _ := rfl }

def partIsColimit (X : GammaSet₂) : IsColimit (partCofan X) := by
  have h (s : Cofan (part X)) {K} (x : X.obj K) (c) (e : base X x = c) :
      (s.inj (base X x)).app K ⟨x, rfl⟩ = (s.inj c).app K ⟨x, e⟩ := by subst e; rfl
  exact Cofan.IsColimit.mk _
    (fun s =>
      { app K := ↾fun x => (s.inj (base X x)).app K ⟨x, rfl⟩
        naturality K L f := ConcreteCategory.hom_ext _ _ fun x => (h s (X.map f x) _ (base_map X f x)).trans
          (ConcreteCategory.congr_hom ((s.inj (base X x)).naturality f) ⟨x, rfl⟩) })
    (fun s c => GammaSet₂.hom_ext fun K x => h s x.1 c x.2)
    fun s m hm => GammaSet₂.hom_ext fun K x => congrArg (fun u : part X (base X x) ⟶ s.pt => u.app K ⟨x, rfl⟩) (hm _)

abbrev Els (X : GammaSet₂) : Type := (Gam.ι ⋙ X).Elementsᵒᵖ

def elementsDiagram (X : GammaSet₂) : Els X ⥤ GammaSet₂ := (CategoryOfElements.π _ ⋙ Gam.ι).op ⋙ coyoneda

def elementsCocone (X : GammaSet₂) : Cocone (elementsDiagram X) where
  pt := X
  ι.app j :=
    { app K := ↾fun f : Gam.ι.obj j.unop.1 ⟶ K => X.map f j.unop.2
      naturality _ _ g := ConcreteCategory.hom_ext _ _ fun f => (map_map X f g _).symm }
  ι.naturality _ _ u := GammaSet₂.hom_ext fun _ f => (map_map X (Gam.ι.map u.unop.1) f _).symm.trans (congrArg (X.map f) u.unop.2)

lemma exists_gam (X : GammaSet₂) {K : FinPt} (x : X.obj K) : ∃ (n : Gam) (z : X.obj (Gam.ι.obj n)) (a : Gam.ι.obj n ⟶ K), X.map a z = x := by
  obtain ⟨n, ⟨e⟩⟩ := K.exists_gam
  exact ⟨n, X.map e.inv x, e.hom, by rw [map_map, e.inv_hom_id]; simp⟩

lemma Flat.part_eq (h : Flat X) {c : X.obj .nil} (j : (Gam.ι ⋙ part X c).Elements) {K : FinPt} (f g : Gam.ι.obj j.1 ⟶ K)
    (e : (part X c).map f j.2 = (part X c).map g j.2) :
    ∃ (k : (Gam.ι ⋙ part X c).Elements) (u : k ⟶ j), Gam.ι.map u.1 ≫ f = Gam.ι.map u.1 ≫ g := by
  obtain ⟨N, z, a, h1, h2⟩ := h.exists_eq f g j.2.1 (congrArg Subtype.val e)
  obtain ⟨n, z, b, rfl⟩ := exists_gam X z
  rw [map_map] at h1
  exact ⟨.mk (obj := n) ⟨z, (base_map X _ z).symm.trans ((congrArg (base X) h1).trans j.2.2)⟩, ⟨InducedCategory.homMk (b ≫ a), Subtype.ext h1⟩,
    show (b ≫ a) ≫ f = (b ≫ a) ≫ g by rw [Category.assoc, Category.assoc, h2]⟩

theorem Flat.isFiltered (h : Flat X) (c : X.obj .nil) : IsFiltered (Els (part X c)) := by
  have : Nonempty (Gam.ι ⋙ part X c).Elements := by
    obtain ⟨n, z, -⟩ := exists_gam (part X c) (K := .nil)
      ⟨c, by rw [base, show FinPt.null .nil .nil = 𝟙 _ from FinPt.hom_ext fun k => k.elim]; simp⟩
    exact ⟨.mk (obj := n) z⟩
  have : IsCofiltered (Gam.ι ⋙ part X c).Elements :=
    { cone_objs i j := by
        obtain ⟨N, z, a, b, h1, h2⟩ := h.exists_span i.2.1 j.2.1 (i.2.2.trans j.2.2.symm)
        obtain ⟨n, z, u, rfl⟩ := exists_gam X z
        rw [map_map] at h1 h2
        exact ⟨.mk (obj := n) ⟨z, (base_map X _ z).symm.trans ((congrArg (base X) h1).trans i.2.2)⟩,
          ⟨InducedCategory.homMk (u ≫ a), Subtype.ext h1⟩, ⟨InducedCategory.homMk (u ≫ b), Subtype.ext h2⟩, trivial⟩
      cone_maps i j f g := by
        obtain ⟨k, u, e⟩ := h.part_eq i (Gam.ι.map f.1) (Gam.ι.map g.1) (f.2.trans g.2.symm)
        exact ⟨k, u, Functor.Elements.hom_ext (InducedCategory.hom_ext e)⟩ }
  infer_instance

def Flat.elementsIsColimit (h : Flat X) (c : X.obj .nil) : IsColimit (elementsCocone (part X c)) :=
  have := h.isFiltered c
  evaluationJointlyReflectsColimits _ fun K => Types.FilteredColimit.isColimitOf' _ _
    (fun x => by
      obtain ⟨n, z, a, e⟩ := exists_gam (part X c) (K := K) x
      exact ⟨op (.mk (obj := n) z), a, e.symm⟩)
    fun j f g e => by
      obtain ⟨k, u, e⟩ := h.part_eq j.unop (K := K) f g e
      exact ⟨op k, u.op, e⟩

theorem Flat.induction (P : GammaSet₂ → Prop) (corep : ∀ n : Gam, P (corep (Gam.ι.obj n)))
    (filtered : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ GammaSet₂) (c : Cocone F), IsColimit c → (∀ j, P (F.obj j)) → P c.pt)
    (sum : ∀ (J : Type) (F : Discrete J ⥤ GammaSet₂) (c : Cocone F), IsColimit c → (∀ j, P (F.obj j)) → P c.pt) (h : Flat X) : P X :=
  sum _ _ _ (partIsColimit X) fun c =>
    have := h.isFiltered c.as
    filtered _ _ _ (h.elementsIsColimit c.as) fun j => corep j.unop.1

theorem Flat.isIso_app {C : Type*} [Category* C] {F G : GammaSet₂ ⥤ C} (η : F ⟶ G)
    [PreservesFilteredColimitsOfSize.{0, 0} F] [PreservesFilteredColimitsOfSize.{0, 0} G]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) F] [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]
    (hη : ∀ n : Gam, IsIso (η.app (corep (Gam.ι.obj n)))) (h : Flat X) : IsIso (η.app X) := by
  have key (J : Type) [SmallCategory J] (D : J ⥤ GammaSet₂) [PreservesColimit D F] [PreservesColimit D G] (c : Cocone D) (hc : IsColimit c)
      (hD : ∀ j, IsIso (η.app (D.obj j))) : IsIso (η.app c.pt) :=
    have : IsIso (Functor.whiskerLeft D η) := (NatTrans.isIso_iff_isIso_app _).2 hD
    isIso_app_coconePt_of_preservesColimit D η c hc
  exact h.induction (fun X => IsIso (η.app X)) hη (fun J _ _ D => key J D) fun J D => key _ D

end GammaSet₂
end ArtinAllFields.GammaSpaceModel
