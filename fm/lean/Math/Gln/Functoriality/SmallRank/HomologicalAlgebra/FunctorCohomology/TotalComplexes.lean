import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
universe v u
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {σ : R →+* R'}
section
variable {P P' : Fab C} {F : C ⥤ ModuleCat.{0} R} {F' : C ⥤ ModuleCat.{0} R'}
theorem FunctorExtGroup.mapSemilinear_precomp (u : (ab R).obj F ⟶ (ab R').obj F') (h : Semi σ u) {a q n : ℕ}
    (e : Ext.{2} P' P a) (hn : a + q = n) (x : FunctorExtGroup P F q) :
    FunctorExtGroup.semilinearMap₂ u h (FunctorExtGroup.pre e hn x) = FunctorExtGroup.pre e hn (FunctorExtGroup.semilinearMap₂ u h x) :=
  Ext.comp_assoc_of_third_deg_zero e x _ hn
theorem semi_map {F₂ : C ⥤ ModuleCat.{0} R} (u : F ⟶ F₂) : Semi (RingHom.id R) ((ab R).map u) :=
  fun r => by simp [← Functor.map_comp]
theorem FunctorExtGroup.mapSemilinear_eq_map {F₂ : C ⥤ ModuleCat.{0} R} (u : F ⟶ F₂) {q : ℕ} (x : FunctorExtGroup P F q) :
    FunctorExtGroup.semilinearMap₂ _ (semi_map u) x = FunctorExtGroup.map u x := rfl
theorem FunctorExtGroup.functorExtGroup_pullback_add (u v : P' ⟶ P) {q : ℕ} (x : FunctorExtGroup P F q) : FunctorExtGroup.pb (u + v) x = FunctorExtGroup.pb u x + FunctorExtGroup.pb v x :=
  (congrArg (Ext.comp · x (zero_add q)) (Ext.mk₀_add u v)).trans (Ext.add_comp _ _ _ _)
theorem pull_eq (G : C' ⥤ C) {E : Fab C} {E' : Fab C'} (e : G ⋙ E ⟶ E') (q : ℕ) (x) :
    pull G e q x = (extWhiskerHom G x).comp (Ext.mk₀ e) (add_zero q) := rfl
end
namespace ContractibleSemisimplicialFunctor
variable (S : ContractibleSemisimplicialFunctor.{v} C) (Φ : Type v ⥤ AddCommGrpCat.{1}) (F : C ⥤ ModuleCat.{0} R)
theorem row_d (q a : ℕ) (x : FunctorExtGroup ((post Φ).obj (S.X a)) F q) :
    (((S.res Φ).resolutionCouple F).row q).d a x =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • FunctorExtGroup.pb ((post Φ).map (S.f a i)) x := by
  let Ψ : ((post Φ).obj (S.X (a + 1)) ⟶ (post Φ).obj (S.X a)) →+
      FunctorExtGroup ((post Φ).obj (S.X (a + 1))) F q :=
    AddMonoidHom.mk' (fun u => FunctorExtGroup.pb u x) fun u v => FunctorExtGroup.functorExtGroup_pullback_add u v x
  refine ((S.res Φ).resolutionCouple_row_d F q a x).trans ((congrArg Ψ (S.res_d Φ a)).trans ?_)
  rw [ContractibleSemisimplicialFunctor.d, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
variable {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] [∀ n, Module R' (X n)]
  {f : ∀ n, Fin (n + 2) → (X n →ₗ[R'] X (n + 1))}
  (h : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ x, f (n + 1) j.succ (f n i x) =
      f (n + 1) i.castSucc (f n j x))
def rowTo (q : ℕ) (u : ∀ a, FunctorExtGroup ((post Φ).obj (S.X a)) F q →ₛₗ[σ] X a)
    (e : ∀ a i x, u (a + 1) (FunctorExtGroup.pb ((post Φ).map (S.f a i)) x) = f a i (u a x)) :
    Cx.Hom σ (((S.res Φ).resolutionCouple F).row q) (Cx.alt X f h) where
  f := u
  comm a x := by
    refine (congrArg (u (a + 1)) (S.row_d Φ F q a x)).trans (Eq.trans ?_ (Cx.alt_d f h a _).symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ (e a i x))
def rowOf {τ : R' →+* R} (q : ℕ) (u : ∀ a, X a →ₛₗ[τ] FunctorExtGroup ((post Φ).obj (S.X a)) F q)
    (e : ∀ a i x, u (a + 1) (f a i x) = FunctorExtGroup.pb ((post Φ).map (S.f a i)) (u a x)) :
    Cx.Hom τ (Cx.alt X f h) (((S.res Φ).resolutionCouple F).row q) where
  f := u
  comm a x := by
    refine (congrArg (u (a + 1)) (Cx.alt_d f h a x)).trans (Eq.trans ?_ (S.row_d Φ F q a _).symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ (e a i x))
end ContractibleSemisimplicialFunctor
section
variable {hX : C ⥤ Type}
def tot (k' : hX.Elements ⥤ Type) : C ⥤ Type where
  obj c := Σ x : hX.obj c, k'.obj (hX.elementsMk c x)
  map {c c'} g := TypeCat.ofHom fun z =>
    ⟨hX.map g z.1, k'.map (X := hX.elementsMk c z.1) (Y := hX.elementsMk c' (hX.map g z.1)) ⟨g, rfl⟩ z.2⟩
  map_id c := by
    ext z : 3
    have : ∀ x' (e : hX.map (𝟙 c) z.1 = x'), (⟨x', k'.map (X := hX.elementsMk c z.1) (Y := hX.elementsMk c x') ⟨𝟙 c, e⟩
        z.2⟩ : Σ x : hX.obj c, k'.obj (hX.elementsMk c x)) =
          ⟨_, k'.map (X := hX.elementsMk c z.1) (Y := hX.elementsMk c (hX.map (𝟙 c) z.1)) ⟨𝟙 c, rfl⟩ z.2⟩ := by
      rintro _ rfl; rfl
    exact (this z.1 (hX.map_id_apply _ _)).symm.trans (congrArg (Sigma.mk z.1) (k'.map_id_apply _ _))
  map_comp {c c' c''} f g := by
    ext z : 3
    have : ∀ x' (e : hX.map (f ≫ g) z.1 = x'), (⟨x', k'.map (X := hX.elementsMk c z.1) (Y := hX.elementsMk c'' x') ⟨f ≫ g, e⟩
        z.2⟩ : Σ x : hX.obj c'', k'.obj (hX.elementsMk c'' x)) =
          ⟨_, k'.map (X := hX.elementsMk c z.1) (Y := hX.elementsMk c'' (hX.map (f ≫ g) z.1)) ⟨f ≫ g, rfl⟩ z.2⟩ := by
      rintro _ rfl; rfl
    exact (this _ (hX.map_comp_apply _ _ _)).symm.trans (congrArg (Sigma.mk _)
      (k'.map_comp_apply (X := hX.elementsMk c z.1) (Y := hX.elementsMk c' _) (Z := hX.elementsMk c'' _) ⟨f, rfl⟩ ⟨g, rfl⟩ z.2))
def totη (k' : hX.Elements ⥤ Type) : k' ⟶ CategoryOfElements.π hX ⋙ tot k' where
  app e := TypeCat.ofHom fun y => ⟨e.2, y⟩
  naturality := by
    rintro @⟨c, x⟩ @⟨c', x'⟩ ⟨g, h⟩
    have : ∀ x' (h : hX.map (X := c) (Y := c') g x = x') y, (⟨x', k'.map (X := hX.elementsMk c x) (Y := hX.elementsMk c' x')
        ⟨g, h⟩ y⟩ : (tot k').obj c') = (tot k').map g ⟨x, y⟩ := by rintro _ rfl y; rfl
    ext y : 3
    exact this x' h y
theorem totη_isTot (k' : hX.Elements ⥤ Type) : IsTot (totη k') := fun _ => bijective_id
variable (hX) in
def ptη : ptF hX.Elements ⟶ CategoryOfElements.π hX ⋙ hX where
  app e := TypeCat.ofHom fun _ => e.2
  naturality _ _ g := by ext; exact g.2.symm
theorem ptη_isTot : IsTot (ptη hX) := fun _ =>
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ e => by obtain rfl : _ = _ := e; rfl, fun x => ⟨⟨x, ⟨⟩⟩, rfl⟩⟩
variable {k' : hX.Elements ⥤ Type} {k : C ⥤ Type} (η : k' ⟶ CategoryOfElements.π hX ⋙ k)
def FunctorExtGroup.sl (F : C ⥤ ModuleCat.{0} R) (q : ℕ) :
    FunctorExtGroup (FreeAbelianFunctor.obj k) F q →ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj k') (CategoryOfElements.π hX ⋙ F) q :=
  FunctorExtGroup.pb (P := CategoryOfElements.π hX ⋙ FreeAbelianFunctor.obj k) (F := CategoryOfElements.π hX ⋙ F) (FreeAbelianFunctor.map η) ∘ₗ
    FunctorExtGroup.res (CategoryOfElements.π hX) (P := FreeAbelianFunctor.obj k) (F := F)
theorem FunctorExtGroup.sl_bij (h : IsTot η) (F : C ⥤ ModuleCat.{0} R) (q : ℕ) : Bijective (FunctorExtGroup.sl η F q) :=
  slice C hX k' k η h R F q
def FunctorExtGroup.slEqv (hX : C ⥤ Type) (F : C ⥤ ModuleCat.{0} R) (q : ℕ) :
    FunctorExtGroup (FreeAbelianFunctor.obj hX) F q ≃ₗ[R] FunctorExtGroup (ZZ hX.Elements) (CategoryOfElements.π hX ⋙ F) q :=
  LinearEquiv.ofBijective _ (FunctorExtGroup.sl_bij _ ptη_isTot F q)
def elementsOfElements : k'.Elements ⥤ k.Elements where
  obj e := k.elementsMk e.1.1 (η.app e.1 e.2)
  map g := ⟨g.1.1, (NatTrans.naturality_apply η g.1 _).symm.trans (congrArg _ g.2)⟩
theorem elementsOfElements_π : elementsOfElements η ⋙ CategoryOfElements.π k =
    CategoryOfElements.π k' ⋙ CategoryOfElements.π hX := rfl
theorem elementsOfElements_eqv (h : IsTot η) : (elementsOfElements η).IsEquivalence := by
  have : (elementsOfElements η).Faithful := ⟨fun e => Functor.Elements.Hom.ext (Functor.Elements.Hom.ext (congrArg (fun t => t.1) e))⟩
  have : (elementsOfElements η).Full := ⟨by
    rintro @⟨@⟨c, x⟩, y⟩ @⟨@⟨c', x'⟩, y'⟩ ⟨g : c ⟶ c', hg : k.map g (η.app (hX.elementsMk c x) y) = η.app (hX.elementsMk c' x') y'⟩
    let g' : hX.elementsMk c x ⟶ hX.elementsMk c' (hX.map g x) := ⟨g, rfl⟩
    have := (h c').1 (a₁ := ⟨hX.map g x, k'.map g' y⟩) (a₂ := ⟨x', y'⟩)
      ((NatTrans.naturality_apply η g' y).trans hg)
    obtain ⟨rfl, e⟩ := Sigma.mk.inj this
    exact ⟨⟨g', eq_of_heq e⟩, rfl⟩⟩
  have : (elementsOfElements η).EssSurj := ⟨by
    rintro @⟨c, z⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (h c).2 z
    exact ⟨k'.elementsMk (hX.elementsMk c x) y, ⟨Iso.refl _⟩⟩⟩
  exact {}
end
theorem FunctorExtGroup.init_succ {c₀ : C} (h : IsInitial c₀) {F : C ⥤ ModuleCat.{0} R} {q : ℕ}
    (x : FunctorExtGroup (ZZ C) F (q + 1)) : x = 0 :=
  have : Projective (ZZ C) := (Bas.init h).proj; FunctorExtGroup.proj x
def piF {ι : Type} (F : ι → C ⥤ ModuleCat.{0} R) : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (∀ i, (F i).obj c)
  map g := ModuleCat.ofHom (LinearMap.pi fun i => ((F i).map g).hom ∘ₗ LinearMap.proj i)
  map_id c := by ext x i; simp
  map_comp _ _ := by ext x i; simp
def piProjection {ι : Type} (F : ι → C ⥤ ModuleCat.{0} R) (i : ι) : piF F ⟶ F i where
  app _ := ModuleCat.ofHom (LinearMap.proj i)
  naturality _ _ _ := rfl
theorem pi_exact {ι : Type} {A B D : ι → Type*} [∀ i, Zero (D i)] {f : ∀ i, A i → B i}
    {g : ∀ i, B i → D i} (h : ∀ i, Exact (f i) (g i)) :
    Exact (fun (x : ∀ i, A i) i => f i (x i)) fun (x : ∀ i, B i) i => g i (x i) := fun x =>
  ⟨fun e => by
    choose y hy using fun i => (h i (x i)).1 (congrFun e i)
    exact ⟨y, funext hy⟩, by rintro ⟨y, rfl⟩; exact funext fun i => (h i).apply_apply_eq_zero _⟩
def Couple.pi {ι : Type} (K : ι → Couple.{u} R) : Couple.{u} R where
  E q a := ∀ i, (K i).E q a
  A q a := ∀ i, (K i).A q a
  r q a := LinearMap.pi fun i => (K i).r q a ∘ₗ LinearMap.proj i
  s q a := LinearMap.pi fun i => (K i).s q a ∘ₗ LinearMap.proj i
  δ q a := LinearMap.pi fun i => (K i).δ q a ∘ₗ LinearMap.proj i
  exA q a := pi_exact fun i => (K i).exA q a
  exS q a := pi_exact fun i => (K i).exS q a
  exD q a := pi_exact fun i => (K i).exD q a
  inj a _ _ e := funext fun i => (K i).inj a (congrFun e i)
def Couple.Hom.pi {ι : Type} {K : Couple.{v} R} {K' : ι → Couple.{u} R}
    (φ : ∀ i, Couple.Hom (RingHom.id R) K (K' i)) : Couple.Hom (RingHom.id R) K (Couple.pi K') where
  e q a := LinearMap.pi fun i => (φ i).e q a
  f q a := LinearMap.pi fun i => (φ i).f q a
  hr q a x := funext fun i => (φ i).hr q a x
  hs q a x := funext fun i => (φ i).hs q a x
  hδ q a x := funext fun i => (φ i).hδ q a x
theorem FunctorExtGroup.pi_bij {ι : Type} (P : Fab C) (F : ι → C ⥤ ModuleCat.{0} R) (q : ℕ) :
    Bijective (LinearMap.pi fun i => FunctorExtGroup.map (P := P) (q := q) (piProjection F i)) := by
  refine (Couple.Hom.pi fun i => (Res.std P).coupleMapLinear (piProjection F i)).bijective_abutment_of_bijective (fun q a => ?_) q 0
  have := Res.std_proj P a
  cases q with
  | succ q => exact ⟨fun x y _ => (FunctorExtGroup.proj x).trans (FunctorExtGroup.proj y).symm,
      fun y => ⟨0, funext fun i => (FunctorExtGroup.proj _).trans (FunctorExtGroup.proj (y i)).symm⟩⟩
  | zero =>
    have k : ∀ (x : FunctorExtGroup ((Res.std P).X a) (piF F) 0) i c t,
        ((FunctorExtGroup.hom (FunctorExtGroup.map (piProjection F i) x)).app c t).down = ((FunctorExtGroup.hom x).app c t).down i :=
      fun x i c t => by rw [FunctorExtGroup.hom_map]; rfl
    refine ⟨fun x y e => FunctorExtGroup.hom.injective ?_, fun y => ?_⟩
    · ext c t
      exact ULift.ext _ _ (funext fun i => (k x i c t).symm.trans
        ((congrArg (fun w => ((FunctorExtGroup.hom w).app c t).down) (congrFun e i)).trans (k y i c t)))
    · let u : (Res.std P).X a ⟶ (ab R).obj (piF F) :=
        { app c := AddCommGrpCat.ofHom (AddMonoidHom.mk'
            (fun t => ULift.up fun i => ((FunctorExtGroup.hom (y i)).app c t).down) fun s t =>
              congrArg ULift.up (funext fun i => congrArg ULift.down (map_add _ s t)))
          naturality _ _ g := by
            ext t
            exact congrArg ULift.up (funext fun i =>
              congrArg ULift.down (NatTrans.naturality_apply (FunctorExtGroup.hom (y i)) g t)) }
      refine ⟨FunctorExtGroup.hom.symm u, funext fun i => FunctorExtGroup.hom.injective ?_⟩
      refine (FunctorExtGroup.hom_map _ _).trans ?_
      rw [AddEquiv.apply_symm_apply]; rfl
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
  {F₁ : C ⥤ ModuleCat.{0} S₁} {F₂ : C ⥤ ModuleCat.{0} S₂}
namespace LC
def functorExtPostcomp {P : Fab C} (u : (ab S₁).obj F₁ ⟶ (ab S₂).obj F₂) {q : ℕ} : FunctorExtGroup P F₁ q →+ FunctorExtGroup P F₂ q :=
  (Ext.mk₀ u).postcomp P (add_zero q)
theorem eval_postcomp {h : C ⥤ Type 1} (u : (ab S₁).obj F₁ ⟶ (ab S₂).obj F₂) (c y)
    (x : FunctorExtGroup (Z1.obj h) F₁ 0) : FunctorExtGroup.ev c y (functorExtPostcomp u x) = (u.app c ⟨FunctorExtGroup.ev c y x⟩).down := by
  obtain ⟨v, rfl⟩ := FunctorExtGroup.hom.symm.surjective x
  have : FunctorExtGroup.hom (functorExtPostcomp u (FunctorExtGroup.hom.symm v)) = v ≫ u :=
    (congrArg FunctorExtGroup.hom (Ext.mk₀_comp_mk₀ v _)).trans (FunctorExtGroup.hom.apply_symm_apply _)
  change ((FunctorExtGroup.hom _).app c _).down = (u.app c ⟨((FunctorExtGroup.hom _).app c _).down⟩).down
  rw [this, AddEquiv.apply_symm_apply]; rfl
theorem postcomp_precomp {P P' : Fab C} (u : (ab S₁).obj F₁ ⟶ (ab S₂).obj F₂) {a q n : ℕ}
    (e : Ext.{2} P' P a) (hn : a + q = n) (x : FunctorExtGroup P F₁ q) :
    functorExtPostcomp u (FunctorExtGroup.pre e hn x) = FunctorExtGroup.pre e hn (functorExtPostcomp u x) := Ext.comp_assoc_of_third_deg_zero e x _ hn
theorem edge_postcomp (r : Res C) (u : (ab S₁).obj F₁ ⟶ (ab S₂).obj F₂) (a : ℕ)
    (z : ((r.resolutionCouple F₁).row 0).Z a) (z' : ((r.resolutionCouple F₂).row 0).Z a)
    (h : z'.1 = functorExtPostcomp (P := r.X a) u z.1) :
    (r.resolutionCouple F₂).edge a (Cx.cl _ a z') = functorExtPostcomp (P := r.Z 0) u ((r.resolutionCouple F₁).edge a (Cx.cl _ a z)) := by
  obtain ⟨e, rfl⟩ := ((r.resolutionCouple F₁).cyc a).surjective z
  obtain rfl : z' = (r.resolutionCouple F₂).rz 0 a (functorExtPostcomp (P := r.Z a) u e) :=
    Subtype.ext (h.trans (postcomp_precomp u _ _ e))
  refine ((r.resolutionCouple F₂).edge_cl a _).trans (Eq.trans ?_ (congrArg _ ((r.resolutionCouple F₁).edge_cl a e).symm))
  exact (r.D_eq F₂ a 0 a _ _).trans ((postcomp_precomp u _ _ e).symm.trans
    (congrArg (functorExtPostcomp u) (r.D_eq F₁ a 0 a (zero_add a) e).symm))
theorem postcomp_bijective {P : Fab C} (u : (ab S₁).obj F₁ ⟶ (ab S₂).obj F₂) [IsIso u] (q : ℕ) :
    Bijective (functorExtPostcomp (P := P) (q := q) u) :=
  bijective_iff_has_inverse.2 ⟨functorExtPostcomp (inv u),
    fun x => (post_post (P := P) x _ _).trans (by rw [IsIso.hom_inv_id]; exact Ext.comp_mk₀_id _),
    fun x => (post_post (P := P) x _ _).trans (by rw [IsIso.inv_hom_id]; exact Ext.comp_mk₀_id _)⟩
theorem transfer (h : C ⥤ Type) (α : ∀ c, h.obj c → (F₁.obj c ≃+ F₂.obj c))
    (nat : ∀ {c c'} (a : c ⟶ c') z x, α c' (h.map a z) (F₁.map a x) = F₂.map a (α c z x)) :
    ∃ Ψ : ∀ q, FunctorExtGroup (FreeAbelianFunctor.obj h) F₁ q ≃+ FunctorExtGroup (FreeAbelianFunctor.obj h) F₂ q,
      (∀ q (s₁ : S₁) (s₂ : S₂), (∀ c z x, α c z (s₁ • x) = s₂ • α c z x) →
        ∀ y, Ψ q (s₁ • y) = s₂ • Ψ q y) ∧
      ∀ c z y, FunctorExtGroup.ev (h := h ⋙ uliftFunctor.{1}) c ⟨z⟩ (Ψ 0 y) =
        α c z (FunctorExtGroup.ev (h := h ⋙ uliftFunctor.{1}) c ⟨z⟩ y) := by
  let w : (ab S₁).obj (CategoryOfElements.π h ⋙ F₁) ⟶ (ab S₂).obj (CategoryOfElements.π h ⋙ F₂) :=
    { app e := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ULift.up (α e.1 e.2 x.down))
        fun x y => congrArg ULift.up (map_add (α e.1 e.2) x.down y.down))
      naturality e e' g := by
        ext x
        exact congrArg ULift.up ((congrArg (α e'.1 · _) g.2.symm).trans (nat g.1 e.2 x.down)) }
  have : ∀ e, IsIso (w.app e) := fun e => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun x y k => ULift.ext _ _ ((α e.1 e.2).injective (congrArg ULift.down k)),
      fun y => ⟨⟨(α e.1 e.2).symm y.down⟩, congrArg ULift.up ((α e.1 e.2).apply_symm_apply _)⟩⟩
  have : IsIso w := NatIso.isIso_of_isIso_app w
  refine ⟨fun q => (FunctorExtGroup.slEqv h F₁ q).toAddEquiv.trans ((AddEquiv.ofBijective _ (postcomp_bijective w q)).trans
    (FunctorExtGroup.slEqv h F₂ q).toAddEquiv.symm), fun q s₁ s₂ e y => ?_, fun c z y => ?_⟩
  · change (FunctorExtGroup.slEqv h F₂ q).symm (functorExtPostcomp w (FunctorExtGroup.slEqv h F₁ q (s₁ • y))) =
      s₂ • (FunctorExtGroup.slEqv h F₂ q).symm (functorExtPostcomp w (FunctorExtGroup.slEqv h F₁ q y))
    refine Eq.trans (congrArg (FunctorExtGroup.slEqv h F₂ q).symm ?_) (map_smul (FunctorExtGroup.slEqv h F₂ q).symm s₂ _)
    refine (congrArg (functorExtPostcomp w) (map_smul (FunctorExtGroup.slEqv h F₁ q) s₁ y)).trans ?_
    generalize FunctorExtGroup.slEqv h F₁ q y = x
    have k : (ab S₁).map (s₁ • 𝟙 _) ≫ w = w ≫ (ab S₂).map (s₂ • 𝟙 _) := by
      ext c x; exact congrArg ULift.up (e c.1 c.2 x.down)
    exact (post_post (P := ZZ _) x _ _).trans ((congrArg (fun u => Ext.comp (X := ZZ _) x
      (Ext.mk₀ u) (add_zero q)) k).trans (post_post (P := ZZ _) x _ _).symm)
  · have k : ∀ {S : Type} [CommRing S] (F : C ⥤ ModuleCat.{0} S) (y : FunctorExtGroup (FreeAbelianFunctor.obj h) F 0),
        FunctorExtGroup.ev (h := ptF h.Elements ⋙ uliftFunctor.{1}) (h.elementsMk c z) ⟨⟨⟩⟩ (FunctorExtGroup.slEqv h F 0 y) =
          FunctorExtGroup.ev (h := h ⋙ uliftFunctor.{1}) c ⟨z⟩ y := fun F y =>
      FunctorHomologicalAlgebra.ev_sl (k := h ⋙ uliftFunctor.{1}) (η := Functor.whiskerRight (ptη h) uliftFunctor.{1}) F
        (h.elementsMk c z) ⟨⟨⟩⟩ y
    refine (k F₂ _).symm.trans ?_
    refine (congrArg (FunctorExtGroup.ev (h := ptF h.Elements ⋙ uliftFunctor.{1}) (h.elementsMk c z) ⟨⟨⟩⟩)
      ((FunctorExtGroup.slEqv h F₂ 0).apply_symm_apply (functorExtPostcomp w (FunctorExtGroup.slEqv h F₁ 0 y)))).trans ?_
    exact (eval_postcomp (h := ptF h.Elements ⋙ uliftFunctor.{1}) w _ _ _).trans (congrArg (α c z) (k F₁ y))
end LC
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian Function
namespace PerfectRingCohomology.CohomologyGaloisAction
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C'] {C'' : Type 1} [Category.{0} C'']
def whS {G G' : C' ⥤ C} (τ : G ⟶ G') (S : ShortComplex (Fab C)) :
    S.map (wh G) ⟶ S.map (wh G') where
  τ₁ := Functor.whiskerRight τ S.X₁
  τ₂ := Functor.whiskerRight τ S.X₂
  τ₃ := Functor.whiskerRight τ S.X₃
  comm₁₂ := by ext c : 2; exact S.f.naturality (τ.app c)
  comm₂₃ := by ext c : 2; exact S.g.naturality (τ.app c)
theorem sq_assoc {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasExt.{2} 𝒜] {X₃ X₃' X₁ X₁' Y Y' : 𝒜} {q : ℕ}
    (c : Ext.{2} X₃ X₁ 1) (c' : Ext.{2} X₃' X₁' 1) (y : Ext.{2} X₁ Y q) (y' : Ext.{2} X₁' Y' q)
    (t₁ : X₁ ⟶ X₁') (t₃ : X₃ ⟶ X₃') (tY : Y ⟶ Y')
    (e : y.comp (Ext.mk₀ tY) (add_zero q) = (Ext.mk₀ t₁).comp y' (zero_add q))
    (n : c.comp (Ext.mk₀ t₁) (add_zero 1) = (Ext.mk₀ t₃).comp c' (zero_add 1)) :
    (c.comp y (add_comm 1 q)).comp (Ext.mk₀ tY) (add_zero _) =
      (Ext.mk₀ t₃).comp (c'.comp y' (add_comm 1 q)) (zero_add _) := by
  rw [Ext.comp_assoc (a₁₂ := q + 1) (a₂₃ := q) (a := q + 1) _ _ _ (by lia) (by lia) (by lia), e,
      ← Ext.comp_assoc (a₁₂ := 1) (a₂₃ := q) (a := q + 1) _ _ _ (by lia) (by lia) (by lia), n]
  exact Ext.comp_assoc (a₁₂ := 1) (a₂₃ := q + 1) (a := q + 1) _ _ _ (by lia) (by lia) (by lia)
theorem extRestrict_natTrans {G G' : C' ⥤ C} (τ : G ⟶ G') {Y : Fab C} : ∀ q P (x : Ext.{2} P Y q),
    (extWhiskerHom G x).comp (Ext.mk₀ (Functor.whiskerRight τ Y)) (add_zero q) =
      (Ext.mk₀ (Functor.whiskerRight τ P)).comp (extWhiskerHom G' x) (zero_add q) := by
  refine ext_ind _ (fun P u => ?_) fun q S h y e => ?_
  · rw [extWhiskerHom_mk_zero, extWhiskerHom_mk_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    ext c : 2
    exact (u.naturality (τ.app c)).symm
  · have n := (h.map_of_exact (wh G)).extClass_naturality (h.map_of_exact (wh G')) (whS τ S)
    rw [extWhiskerHom_comp, extWhiskerHom_comp, extWhiskerHom_extClass, extWhiskerHom_extClass]
    exact sq_assoc _ _ _ _ _ _ _ e n
theorem ZZ_map_eq_id {c c' : C} (a : c ⟶ c') : (ZZ C).map a = 𝟙 _ :=
  (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free).map_id _
theorem extRestrict_postcomp_comp (G : C' ⥤ C) {P E E₂ : Fab C} {E' E₂' : Fab C'} (e : G ⋙ E ⟶ E') (e₂ : G ⋙ E₂ ⟶ E₂')
    (a : E ⟶ E₂) (a' : E' ⟶ E₂') (w : Functor.whiskerLeft G a ≫ e₂ = e ≫ a') {q : ℕ} (x : Ext.{2} P E q) :
    (extWhiskerHom G (x.comp (Ext.mk₀ a) (add_zero q))).comp (Ext.mk₀ e₂) (add_zero q) =
      ((extWhiskerHom G x).comp (Ext.mk₀ e) (add_zero q)).comp (Ext.mk₀ a') (add_zero q) := by
  rw [extWhiskerHom_postcomp, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, w]
theorem extRestrict_comp_whiskerLeft (G : C' ⥤ C) (G' : C'' ⥤ C') {P E : Fab C} {E' : Fab C'} {E'' : Fab C''}
    (e : G ⋙ E ⟶ E') (e' : G' ⋙ E' ⟶ E'') {q : ℕ} (x : Ext.{2} P E q) :
    (extWhiskerHom G' ((extWhiskerHom G x).comp (Ext.mk₀ e) (add_zero q))).comp (Ext.mk₀ e') (add_zero q) =
      (extWhiskerHom (G' ⋙ G) x).comp (Ext.mk₀ (Functor.whiskerLeft G' e ≫ e')) (add_zero q) := by
  rw [extWhiskerHom_postcomp, extRestrict_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
theorem pull_post (G : C' ⥤ C) {E E₂ : Fab C} {E' E₂' : Fab C'} (e : G ⋙ E ⟶ E') (e₂ : G ⋙ E₂ ⟶ E₂')
    (a : E ⟶ E₂) (a' : E' ⟶ E₂') (w : Functor.whiskerLeft G a ≫ e₂ = e ≫ a') (q : ℕ) (x) :
    pull G e₂ q (x.comp (Ext.mk₀ a) (add_zero q)) = (pull G e q x).comp (Ext.mk₀ a') (add_zero q) := by
  exact extRestrict_postcomp_comp G e e₂ a a' w x
theorem pull_pull (G : C' ⥤ C) (G' : C'' ⥤ C') {E : Fab C} {E' : Fab C'} {E'' : Fab C''}
    (e : G ⋙ E ⟶ E') (e' : G' ⋙ E' ⟶ E'') (q : ℕ) (x) :
    pull G' e' q (pull G e q x) = pull (G' ⋙ G) (Functor.whiskerLeft G' e ≫ e') q x := by
  exact extRestrict_comp_whiskerLeft G G' e e' x
theorem pull_nat {G G' : C' ⥤ C} (τ : G ⟶ G') {E : Fab C} {E' : Fab C'} (e : G ⋙ E ⟶ E')
    (e' : G' ⋙ E ⟶ E') (w : e = Functor.whiskerRight τ E ≫ e') (q : ℕ) (x) :
    pull G e q x = pull G' e' q x := by
  have h : (Functor.whiskerRight τ (ZZ C) : ZZ C' ⟶ ZZ C') = 𝟙 _ := by
    ext c : 2; exact ZZ_map_eq_id (τ.app c)
  have n2 : (Ext.mk₀ (Functor.whiskerRight τ (ZZ C))).comp (extWhiskerHom G' x) (zero_add q) = extWhiskerHom G' x :=
    (congrArg (fun u : ZZ C' ⟶ ZZ C' => (Ext.mk₀ u).comp (extWhiskerHom G' x) (zero_add q)) h).trans
      (Ext.mk₀_id_comp _)
  have n := (extRestrict_natTrans τ q (ZZ C) x).trans n2
  subst w
  rw [pull_eq, pull_eq, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, n]
  rfl
theorem nat_of {F F' : C ⥤ AddCommGrpCat.{1}} {a b : F ⟶ F'}
    (w : ∀ c y, a.app c y = b.app c y) : a = b :=
  NatTrans.ext (funext fun c => AddCommGrpCat.ext (w c))
theorem pull_comp_nat {G₁ : C'' ⥤ C} {G : C' ⥤ C} {G' : C'' ⥤ C'} (τ : G₁ ⟶ G' ⋙ G) {E : Fab C}
    {E' : Fab C'} {E'' : Fab C''} (e₁ : G₁ ⋙ E ⟶ E'') (e : G ⋙ E ⟶ E') (e' : G' ⋙ E' ⟶ E'')
    (w : ∀ c y, e₁.app c y = e'.app c (e.app (G'.obj c) (E.map (τ.app c) y))) (q : ℕ) (x) :
    pull G₁ e₁ q x = pull G' e' q (pull G e q x) :=
  (pull_nat τ e₁ (Functor.whiskerLeft G' e ≫ e') (nat_of w) q x).trans (pull_pull G G' e e' q x).symm
theorem pull_nat' {G G' : C' ⥤ C} (τ : G ⟶ G') {E : Fab C} {E' : Fab C'} (e : G ⋙ E ⟶ E')
    (e' : G' ⋙ E ⟶ E') (w : ∀ c y, e.app c y = e'.app c (E.map (τ.app c) y)) (q : ℕ) (x) :
    pull G e q x = pull G' e' q x :=
  pull_nat τ e e' (nat_of (b := Functor.whiskerRight τ E ≫ e') w) q x
theorem pull_id {E : Fab C} (q : ℕ) (x) : pull (𝟭 C) (𝟙 E) q x = x := by
  rw [pull_eq, extRestrict_id₂]; exact Ext.comp_mk₀_id _
end
end PerfectRingCohomology.CohomologyGaloisAction
end
section

open CategoryTheory CategoryTheory.Abelian Ideal PadicHodge AlgebraicGeometry Function
namespace PerfectRingCohomology.CohomologyGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R₀))

theorem comp_tiltGaloisAction_mul {T : Type} [CommRing T] (g h : Γ p) (s : Fl p →+* T) :
    (RingHom.id T).comp (s.comp (opaqueCopy (σF (g * h)))) = (s.comp (opaqueCopy (σF g))).comp (opaqueCopy (σF h)) := by
  rw [opaqueCopy_eq, opaqueCopy_eq, opaqueCopy_eq]; exact RingHom.ext fun x => congrArg s (σF_mul g h x)
theorem comp_tiltGaloisAction_one {T : Type} [CommRing T] (s : Fl p →+* T) : (RingHom.id T).comp s = s.comp (opaqueCopy (σF 1)) := by
  rw [opaqueCopy_eq]; exact RingHom.ext fun x => congrArg s (σF_one x).symm
theorem θ_id {T A : Type} [CommRing T] [CommRing A] (θ : WittVector p T →+* A) :
    (RingHom.id A).comp θ = θ.comp (WittVector.map (RingHom.id T)) :=
  RingHom.ext fun _ => congrArg θ (WittVector.ext fun _ => rfl)
theorem comp_id_eq {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) :
    (RingHom.id T).comp φ = φ.comp (RingHom.id S) := rfl
def tmul (g h : Γ p) (c : PerfectTestObject p) : c.tw (g * h) ⟶ (c.tw g).tw h :=
  PerfectTestObject.Hom.mk (Pf.Hom.mk (RingHom.id c.T) (comp_tiltGaloisAction_mul g h c.s)) (RingHom.id c.A) (θ_id c.θ)
def twistOneHom (c : PerfectTestObject p) : c ⟶ c.tw 1 :=
  PerfectTestObject.Hom.mk (Pf.Hom.mk (RingHom.id c.T) (comp_tiltGaloisAction_one c.s)) (RingHom.id c.A) (θ_id c.θ)
theorem spec_id {A : Type} [CommRing A] {Y : Scheme.{0}} (x : Spec (CommRingCat.of A) ⟶ Y) :
    Spec.map (CommRingCat.ofHom (RingHom.id A)) ≫ x = x :=
  (congrArg (· ≫ x) (Spec.map_id (CommRingCat.of A))).trans (Category.id_comp _)

def twMul (g h : Fix ι) : twE ι f (g * h) ⟶ twE ι f g ⋙ twE ι f h where
  app c := ⟨tmul g.1 h.1 c.1, Subtype.ext (spec_id c.2.1)⟩
  naturality _ _ a := Functor.Elements.Hom.ext (PerfectTestObject.Hom.ext (Pf.Hom.ext (comp_id_eq a.1.f.f)) (comp_id_eq a.1.g))
def twOne : 𝟭 (TestObjectOverScheme ι f) ⟶ twE ι f 1 where
  app c := ⟨twistOneHom c.1, Subtype.ext (spec_id c.2.1)⟩
  naturality _ _ a := Functor.Elements.Hom.ext (PerfectTestObject.Hom.ext (Pf.Hom.ext (comp_id_eq a.1.f.f)) (comp_id_eq a.1.g))
theorem comap_id' {A : Type} [CommRing A] (q : PrimeSpectrum A) : PrimeSpectrum.comap (RingHom.id A) q = q :=
  PrimeSpectrum.ext (Ideal.comap_id _)
theorem lc_comap {A Z : Type} [CommRing A] (φ : LocallyConstant (PrimeSpectrum A) Z) (q : PrimeSpectrum A) :
    φ q = φ (PrimeSpectrum.comap (RingHom.id A) q) := congrArg φ (comap_id' q).symm
abbrev CohomologyCoefficientFunctor (n : ℕ) : Fab (TestObjectOverScheme ι f) := (ab ℤ_[p]).obj (CategoryOfElements.π (pt ι f) ⋙ Lam p n)
theorem act_r (g : Fix ι) (i : ℕ) {n m : ℕ} (h : m ≤ n) (x : ZModPowCohomology ι f i n) :
    ZModPowCohomology.r ι f i h (ZModPowCohomology.act ι f g i n x) = ZModPowCohomology.act ι f g i m (ZModPowCohomology.r ι f i h x) :=
  (pull_post (twE ι f g) (E := CohomologyCoefficientFunctor ι f n) (E₂ := CohomologyCoefficientFunctor ι f m) (E' := CohomologyCoefficientFunctor ι f n) (E₂' := CohomologyCoefficientFunctor ι f m) (𝟙 _) (𝟙 _)
    ((ab _).map (Functor.whiskerLeft _ (Lam.r h))) ((ab _).map (Functor.whiskerLeft _ (Lam.r h)))
    (NatTrans.ext (funext fun _ => AddCommGrpCat.ext fun _ => rfl)) i x).symm

end
end PerfectRingCohomology.CohomologyGaloisAction
end
section

open CategoryTheory CategoryTheory.Abelian Ideal PadicHodge AlgebraicGeometry Function
namespace PerfectRingCohomology.CohomologyGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R₀))
theorem act_smul (g : Fix ι) (i n : ℕ) (z : ℤ_[p]) (x : ZModPowCohomology ι f i n) :
    ZModPowCohomology.act ι f g i n (z • x) = z • ZModPowCohomology.act ι f g i n x :=
  pull_post (twE ι f g) (E := CohomologyCoefficientFunctor ι f n) (E₂ := CohomologyCoefficientFunctor ι f n) (E' := CohomologyCoefficientFunctor ι f n) (E₂' := CohomologyCoefficientFunctor ι f n) (𝟙 _) (𝟙 _)
    ((ab ℤ_[p]).map (z • 𝟙 (CategoryOfElements.π (pt ι f) ⋙ Lam p n)))
    ((ab ℤ_[p]).map (z • 𝟙 (CategoryOfElements.π (pt ι f) ⋙ Lam p n)))
    (NatTrans.ext (funext fun _ => AddCommGrpCat.ext fun _ => rfl)) i x
theorem lamMap {n : ℕ} {d d' : PerfectTestObject p} (a : d ⟶ d') (y : LocallyConstant (PrimeSpectrum d.A) (ZMod (p ^ n))) (q) :
    DFunLike.coe (F := LocallyConstant (PrimeSpectrum d'.A) (ZMod (p ^ n))) ((Lam p n).map a y) q =
      y (PrimeSpectrum.comap a.g q) := rfl
theorem pt1 {n : ℕ} (g h : Γ p) (c : PerfectTestObject p) (y : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) (q : PrimeSpectrum c.A) :
    y q = DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) ((Lam p n).map (tmul g h c) y) q :=
  (lc_comap y q).trans (lamMap (tmul g h c) y q).symm
theorem pt0 {n : ℕ} (c : PerfectTestObject p) (y : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) (q : PrimeSpectrum c.A) :
    y q = DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) ((Lam p n).map (twistOneHom c) y) q :=
  (lc_comap y q).trans (lamMap (twistOneHom c) y q).symm
def eL (g : Fix ι) (n : ℕ) : twE ι f g ⋙ CohomologyCoefficientFunctor ι f n ⟶ CohomologyCoefficientFunctor ι f n := 𝟙 _
theorem act_mul (g h : Fix ι) (i n : ℕ) (x : ZModPowCohomology ι f i n) :
    ZModPowCohomology.act ι f (g * h) i n x = ZModPowCohomology.act ι f g i n (ZModPowCohomology.act ι f h i n x) :=
  pull_comp_nat (twMul ι f g h) (eL ι f (g * h) n) (eL ι f h n) (eL ι f g n)
    (fun c y => ULift.ext _ _ (LocallyConstant.ext fun q => pt1 g.1 h.1 c.1 y.down q)) i x
theorem act_one (i n : ℕ) (x : ZModPowCohomology ι f i n) : ZModPowCohomology.act ι f 1 i n x = x :=
  (pull_nat' (twOne ι f) (E := CohomologyCoefficientFunctor ι f n) (E' := CohomologyCoefficientFunctor ι f n) (𝟙 _) (eL ι f 1 n)
    (fun c y => ULift.ext _ _ (LocallyConstant.ext fun q => pt0 c.1 y.down q)) i x).symm.trans (pull_id i x)

end
end PerfectRingCohomology.CohomologyGaloisAction
end
section

end
