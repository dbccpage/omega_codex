import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.SuspensionComonoids
import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.SquareRoots
open CategoryTheory MonoidalCategory Limits Simplicial
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def ss (Y : EquivariantSimplicialComplex G) : SingleObj G ⥤ SSet.{0} where
  obj _ :=
    { obj n := {x : Fin (n.unop.len + 1) → Y.V // Y.F.mem x}
      map θ := ↾fun x => ⟨_, Y.F.comp θ.unop.toOrderHom x.2⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map (g : G) := ⟨fun _ => ↾fun x => ⟨_, Y.F.smul g x.2⟩, fun _ _ _ => rfl⟩
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (one_smul G x.1))
  map_comp (g h : G) := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (mul_smul h g x.1))

def sm {Y Z : EquivariantSimplicialComplex G} (f : Y ⟶ Z) : ss Y ⟶ ss Z := ⟨fun _ => ⟨fun _ => ↾fun x => ⟨_, f.mem x.2⟩, fun _ _ _ => rfl⟩,
  fun _ _ g => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => f.smul g _))⟩

theorem contiguous {B : SingleObj G ⥤ SSet.{0}} {Z : EquivariantSimplicialComplex G} (f g : B ⟶ ss Z)
    (h : ∀ i n x (y : Fin (n.unop.len + 1) → Z.V), (∀ k, y k = ((f.app i).app n x).1 k ∨ y k = ((g.app i).app n x).1 k) → Z.F.mem (n := n.unop.len) y) :
    (FlatGammaDiagram.ho p _).map (cm f) = (FlatGammaDiagram.ho p _).map (cm g) := by
  obtain ⟨u, rfl, rfl⟩ : ∃ u : Fin 2 → (B ⟶ ss Z), u 0 = f ∧ u 1 = g := ⟨![f, g], rfl, rfl⟩
  let v {n} (t : (Δ[1] : SSet.{0}).obj n) (k : Fin (n.unop.len + 1)) : Fin 2 := t.down.toOrderHom k
  have m (i n t x) : Z.F.mem fun k => (((u (v t k)).app i).app n x).1 k := h i n x _ fun k => by
    generalize v t k = j
    exact (show j = 0 ∨ j = 1 by omega).imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  exact ho_htpy (B := B) (E := ss Z) ⟨fun i => ⟨fun n => ↾fun x => ⟨_, m i n x.1 x.2⟩,
    fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun k =>
      congrArg (·.1 k) (ConcreteCategory.congr_hom (((u (v x.1 (θ.unop.toOrderHom k))).app i).naturality θ) x.2))⟩,
    fun _ _ g => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun k =>
      congrArg (·.1 k) (ConcreteCategory.congr_hom (congr_app ((u (v x.1 k)).naturality g) n) x.2)))⟩

theorem ho_join (Y Z : EquivariantSimplicialComplex G) : (FlatGammaDiagram.ho p _).map ((co (ss Z)).κ _ ≫ cm (sm (Y.inl Z))) =
    (FlatGammaDiagram.ho p _).map (((co (ss Y)).e ▷ _ ≫ (λ_ _).hom) ≫ cm (sm (Y.inr Z))) := by
  obtain ⟨m, a, b⟩ := exists_prod (ss Y) (ss Z)
  rw [← a, ← b, Category.assoc, Category.assoc, Functor.map_comp _ m, Functor.map_comp _ m]
  let u : ss Y ⊗ ss Z ⟶ ss (Y.join Z) := ⟨fun _ => ⟨fun _ => ↾fun x => ⟨fun k => (x.1.1 k, x.2.1 k), .inl x.1.2⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have h := contiguous (p := p) (CartesianMonoidalCategory.fst _ _ ≫ sm (Y.inl Z)) u fun _ _ x y h =>
    .inl ((congrArg Y.F.mem (funext fun k => (h k).elim (congrArg Prod.fst) (congrArg Prod.fst))).mpr x.1.2)
  have k := contiguous (p := p) (CartesianMonoidalCategory.snd _ _ ≫ sm (Y.inr Z)) u fun _ _ x y h =>
    .inr ((congrArg Z.F.mem (funext fun k => (h k).elim (congrArg Prod.snd) (congrArg Prod.snd))).mpr x.2.2)
  exact _ ≫= h.trans k.symm

theorem inj_incl (Y : EquivariantSimplicialComplex G) (P i n) : Function.Injective (((sm (Y.incl P)).app i).app n) := fun _ _ e => Subtype.ext (congrArg Subtype.val e :)

section
variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

theorem map_sectionProduct_oplax (K : CocommComonoid C) {A B : C} (f : K.X ⟶ A) (g : K.X ⟶ B) : (K.map F).pr (F.map f) (F.map g) = F.map (K.pr f g) ≫ Functor.OplaxMonoidal.δ F _ _ := by
  simp [CocommComonoid.pr]

theorem map_sectionProduct_eq_zero [Preadditive D] (K : CocommComonoid C) {A B : C} {f : K.X ⟶ A} {g : K.X ⟶ B} (h : F.map (K.pr f g) = 0) {Z} {a b : _ ⟶ Z} :
    (∃ e, F.map f ≫ e = a) → (∃ e, F.map g ≫ e = b) → (K.map F).pr a b = 0 := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  rw [← CocommComonoid.pr_left, ← CocommComonoid.pr_right, map_sectionProduct_oplax, h]; simp

theorem join_map (K L : CocommComonoid C) {A : C} {f : K.X ⟶ A} {g : L.X ⟶ A} (h : F.map (L.κ _ ≫ f) = F.map ((K.e ▷ _ ≫ (λ_ _).hom) ≫ g)) :
    (L.map F).κ _ ≫ F.map f = (K.map F).e ▷ _ ≫ (λ_ _).hom ≫ F.map g := by
  refine (cancel_epi (Functor.OplaxMonoidal.δ F _ _)).1 ?_
  simpa only [CocommComonoid.κ, F.map_comp, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.OplaxMonoidal.δ_natural_left_assoc,
    Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.OplaxMonoidal.left_unitality_hom_assoc, Functor.OplaxMonoidal.right_unitality_hom_assoc] using h
end

variable (p G) in
def spaces [Preadditive (HomotopyCategoryOfSpectra p (SingleObj G))] [MonoidalCategory (HomotopyCategoryOfSpectra p (SingleObj G))] [BraidedCategory (HomotopyCategoryOfSpectra p (SingleObj G))] [(FlatGammaDiagram.ho p (SingleObj G)).Braided] :
    Spaces G (HomotopyCategoryOfSpectra p (SingleObj G)) where
  obj Y := (co (ss Y)).map (FlatGammaDiagram.ho p _)
  map f := (FlatGammaDiagram.ho p _).map (cm (sm f))
  id Y := (FlatGammaDiagram.ho p _).map_id (co (ss Y)).X
  comp f g := ((FlatGammaDiagram.ho p _).map_comp (cm (sm f)) (cm (sm g))).symm
  map_e {_ Z} f := ((FlatGammaDiagram.ho p _).map_comp_assoc (cm (sm f)) (co (ss Z)).e _).symm
  map_δ f := by rw [map_sectionProduct_oplax, ← cm_δ, Functor.map_comp_assoc]
  glue {Y P Q L} a b c h := by
    let g : (Y.sub P).sub Q ⟶ Y.sub Q := ⟨id, fun _ _ => rfl, fun m => ⟨m.1.1, m.2⟩⟩
    refine desc_of_level (FlatGammaDiagram.ι.map (cm (sm ((Y.sub P).incl Q)))) (FlatGammaDiagram.ι.map (cm (sm g))) (FlatGammaDiagram.ι.map (cm (sm (Y.incl P)))) (FlatGammaDiagram.ι.map (cm (sm (Y.incl Q))))
      (fun i n K => ?_) a b (h ((Y.sub P).incl Q) g rfl)
    have j (Y : EquivariantSimplicialComplex G) (P) := (inj_incl Y P i n).prodMap (Function.injective_id (α := Option K))
    refine isPushout_types rfl (j _ _) (j _ _) ?_ (fun x => (c _ _ x.1.2).symm.imp (fun m => ⟨(⟨x.1.1, x.1.2, m⟩, x.2), rfl⟩)
      fun m => ⟨(⟨x.1.1, x.1.2, m⟩, x.2), rfl⟩) fun _ _ _ e => j Y P e
    rintro ⟨⟨x, u⟩, k⟩ ⟨⟨y, v⟩, l⟩ e
    obtain rfl : x = y := congrArg (·.1.1) e
    obtain rfl : k = l := congrArg (·.2) e
    exact ⟨(⟨x, v, u.2⟩, k), rfl, rfl⟩
  nil {Y P Q} a c u v := map_sectionProduct_eq_zero _ _ (quot_null (sm (Y.incl P)) (sm (Y.incl Q)) fun _ _ x =>
    (c _ _ x.2).imp (fun m => ⟨⟨x.1, x.2, m⟩, rfl⟩) fun m => ⟨⟨x.1, x.2, m⟩, rfl⟩) (quot_desc _ (inj_incl Y P) a u) (quot_desc _ (inj_incl Y Q) a v)
  join Y Z := join_map _ _ _ (ho_join Y Z)

variable (G) in
def orb : EquivariantSimplicialComplex G := ⟨Option G, none, fun _ => rfl, fun x => ∃ g, x = fun _ => some g, by rintro _ _ _ _ ⟨g, rfl⟩; exact ⟨g, rfl⟩, by rintro _ h _ ⟨g, rfl⟩; exact ⟨h * g, rfl⟩⟩

def val {i n} (x : ((ss (orb G)).obj i).obj n) : SingleObj.star G ⟶ i := Option.getD (x.1 0) (1 : G)

def induce (Z : SingleObj G ⥤ GSp) : SingleObj G ⥤ GSp := ss (orb G) ⋙ cst ⋙ tensorRight (Z.obj (.star G))

def action (Z : SingleObj G ⥤ GSp) : induce Z ⟶ Z where
  app i :=
    { app n := ⟨fun K => ↾fun x => ((Z.map (val (i := i) x.1)).app n).app K x.2, fun _ _ u => ConcreteCategory.hom_ext _ _ fun x => DayConvolution₂.app_map _ u x.2⟩
      naturality _ _ θ := GammaSet₂.hom_ext (by
        rintro K ⟨⟨_, g, rfl⟩, z⟩
        exact ConcreteCategory.congr_hom (congr_app ((Z.map (X := .star G) (Y := i) g).naturality θ) K) z) }
  naturality i j h := GSp.hom_ext (by
    rintro n K ⟨⟨_, g, rfl⟩, z⟩
    exact ConcreteCategory.congr_hom (congr_app (congr_app (Z.map_comp (X := .star G) (Y := i) g h) n) K) z)

theorem exists_const (c : (FlatGammaDiagram.ho p _).obj (co (ss (orb G))).X ⟶ (FlatGammaDiagram.ho p _).obj (𝟙_ _)) : ∃ w, (FlatGammaDiagram.ho p _).map (co (ss (orb G))).e ≫ w = c := by
  have abs {K U Z T N : SingleObj G ⥤ GSp} (e : K ⟶ U) (f : K ⟶ Z) (w : U ⟶ Z) (f' w' : U ⟶ T) (j v : K ⟶ N) (a : N ⟶ Z) (b : N ⟶ T)
      (h1 : stableHomologyEquivalences p _ w) (h2 : stableHomologyEquivalences p _ w') (h3 : stableHomologyEquivalences p _ v) (e1 : j ≫ a = f) (e2 : v ≫ a = e ≫ w) (e3 : v ≫ b = e ≫ w') (e4 : j ≫ b = e ≫ f')
      (c) (h : c ≫ (toHo p _).map w = (toHo p _).map f) : ∃ w, (toHo p _).map e ≫ w = c := by
    have := Localization.inverts (toHo p _) (stableHomologyEquivalences p _) _ h1
    have := Localization.inverts (toHo p _) (stableHomologyEquivalences p _) _ h2
    have := Localization.inverts (toHo p _) (stableHomologyEquivalences p _) _ h3
    generalize toHo p (SingleObj G) = Q at *
    refine ⟨Q.map f' ≫ inv (Q.map w'), Eq.trans (b := Q.map j ≫ inv (Q.map v) ≫ Q.map e) ((cancel_mono (Q.map w')).1 ?_) ((cancel_mono (Q.map w)).1 ?_)⟩
    · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Q.map_comp, ← e3, ← e4]; simp
    · simp only [Category.assoc, h, ← Q.map_comp, ← e1, ← e2]; simp
  obtain ⟨Z, f, w, -, h, e⟩ := exists_roof (p := p) (X := FlatGammaDiagram.ι.obj (co (ss (orb G))).X) (Y := FlatGammaDiagram.ι.obj (𝟙_ _)) c
  let u : sphere ⟶ (FlatGammaDiagram.ι.obj (co (ss (orb G))).X).obj (.star G) := ⟨fun _ => ⟨fun _ => ↾fun k => (⟨_, 1, rfl⟩, k), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  let t (x : sphere ⟶ Z.obj (.star G)) : FlatGammaDiagram.ι.obj (𝟙_ (FlatGammaDiagram (SingleObj G))) ⟶ (Functor.const _).obj (Z.obj (.star G)) := ⟨fun _ => x, fun _ _ _ => rfl⟩
  let s (x : sphere ⟶ Z.obj (.star G)) : FlatGammaDiagram.ι.obj (co (ss (orb G))).X ⟶ induce Z := ⟨fun i => cst.obj ((ss (orb G)).obj i) ◁ x, fun _ _ _ => rfl⟩
  refine abs (FlatGammaDiagram.ι.map (co (ss (orb G))).e) f w (t (u ≫ f.app _)) (t (w.app _)) (s (u ≫ f.app _)) (s (w.app _)) (action Z)
    ⟨fun _ => CartesianMonoidalCategory.snd _ _, fun _ _ _ => rfl⟩ h (fun _ => h _) (fun i => IsEqv.cst_tensor _ ((ss (orb G)).obj i) (h _)) ?_ ?_ rfl rfl c e
  all_goals
    refine NatTrans.ext (funext fun i => GSp.hom_ext ?_)
    rintro n K ⟨⟨_, g, rfl⟩, k⟩
  · have a := ConcreteCategory.congr_hom (congr_app (congr_app (f.naturality (X := .star G) (Y := i) g) n) K) ((u.app n).app K k)
    have b := congrArg (fun g : G => ((f.app i).app n).app K (⟨fun _ => some g, g, rfl⟩, k)) (mul_one g)
    exact a.symm.trans b
  · exact (ConcreteCategory.congr_hom (congr_app (congr_app (w.naturality (X := .star G) (Y := i) g) n) K) k).symm

abbrev DegreeZeroPoint (L : FlatGammaDiagram (SingleObj G)) : Type := ((L.obj (.star G)).obj (.op ⦋0⦌)).X.obj .one

theorem exists_orbit (L : FlatGammaDiagram (SingleObj G)) (x : DegreeZeroPoint L) : ∃ s : (co (ss (orb G))).X ⟶ L, ∀ y, ∃ g : SingleObj.star G ⟶ .star G,
    ((s.app (.star G)).app (.op ⦋0⦌)).f.app _ (gen y) = ((L.map g).app _).f.app _ x := by
  have (X : GSp) (x : (X.obj (.op ⦋0⦌)).obj .one) : ∃ t : sphere ⟶ X, (t.app _).app _ DayConvolution₂.pt = x := by
    let t : GammaSet₂.unit ⟶ X.obj (.op ⦋0⦌) := ⟨fun _ => ↾fun k => (X.obj _).map (FinPt.hom fun _ => k) x,
      fun _ _ u => ConcreteCategory.hom_ext _ _ fun k => (DayConvolution₂.map_map _ (FinPt.hom fun _ => k) u x).symm⟩
    refine ⟨⟨fun n => t ≫ X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op, fun m n θ => t ≫= X.map_comp (SimplexCategory.const m.unop ⦋0⦌ 0).op θ⟩, ?_⟩
    change (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app _ ((X.obj _).map (𝟙 _) x) = x
    simp
  obtain ⟨t, rfl⟩ := this ((FlatGammaDiagram.ι.obj L).obj (.star G)) x
  exact ⟨FlatGammaDiagram.hom ((⟨fun i => cst.obj ((ss (orb G)).obj i) ◁ t, fun _ _ _ => rfl⟩ : FlatGammaDiagram.ι.obj (co (ss (orb G))).X ⟶ induce (FlatGammaDiagram.ι.obj L)) ≫ action _),
    fun y => ⟨val y, rfl⟩⟩

end ArtinAllFields.GammaSpaceModel.Pic
