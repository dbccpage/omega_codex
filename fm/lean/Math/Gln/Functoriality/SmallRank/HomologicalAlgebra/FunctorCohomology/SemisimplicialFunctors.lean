import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.ForMathlib.Compatibility.MemLp
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
universe v
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {R : Type} [CommRing R]
variable (C) in
structure ContractibleSemisimplicialFunctor where
  X : ℕ → C ⥤ Type v
  T : C ⥤ Type v
  f : ∀ a, Fin (a + 2) → (X (a + 1) ⟶ X a)
  ε : X 0 ⟶ T
  ff : ∀ a (i j : Fin (a + 2)), i ≤ j → f (a + 1) j.succ ≫ f a i = f (a + 1) i.castSucc ≫ f a j
  fε : f 0 0 ≫ ε = f 0 1 ≫ ε
  ctr : ∀ c, ∃ (s₀ : T.obj c → (X 0).obj c) (s : ∀ a, (X a).obj c → (X (a + 1)).obj c),
    (∀ x, ε.app c (s₀ x) = x) ∧ (∀ a x, (f a (Fin.last _)).app c (s a x) = x) ∧
    (∀ x, (f 0 0).app c (s 0 x) = s₀ (ε.app c x)) ∧
    ∀ a (i : Fin (a + 2)) x, (f (a + 1) i.castSucc).app c (s (a + 1) x) = s a ((f a i).app c x)
abbrev post (Φ : Type v ⥤ AddCommGrpCat.{1}) : (C ⥤ Type v) ⥤ Fab C :=
  (Functor.whiskeringRight _ _ _).obj Φ
abbrev Φ₀ : Type ⥤ AddCommGrpCat.{1} := CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free
abbrev Z1 : (C ⥤ Type 1) ⥤ Fab C := post AddCommGrpCat.free
theorem ZF_obj_eq_Z1_obj_ulift (h : C ⥤ Type) : FreeAbelianFunctor.obj h = Z1.obj (h ⋙ CategoryTheory.uliftFunctor.{1}) := rfl
namespace ContractibleSemisimplicialFunctor
variable (S : ContractibleSemisimplicialFunctor.{v} C) (Φ : Type v ⥤ AddCommGrpCat.{1})
def d (a : ℕ) : (post Φ).obj (S.X (a + 1)) ⟶ (post Φ).obj (S.X a) :=
  ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • (post Φ).map (S.f a i)
theorem d_app (a : ℕ) (c : C) :
    (S.d Φ a).app c = ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • Φ.map ((S.f a i).app c) := by
  rw [d, NatTrans.app_sum]; rfl
theorem dd (a : ℕ) : S.d Φ (a + 1) ≫ S.d Φ a = 0 := by
  rw [← alt_sq (fun j i => (post Φ).map (S.f (a + 1) j ≫ S.f a i))
    fun i j e => congrArg _ (S.ff a i j e)]
  simp only [d, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Functor.map_comp, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
theorem dε : S.d Φ 0 ≫ (post Φ).map S.ε = 0 := by
  have : S.d Φ 0 = (post Φ).map (S.f 0 0) - (post Φ).map (S.f 0 1) :=
    (Fin.sum_univ_two _).trans (by simp [sub_eq_add_neg])
  rw [this, Preadditive.sub_comp, ← Functor.map_comp, ← Functor.map_comp, S.fε, sub_self]
theorem ex (c : C) : Surjective (((post Φ).map S.ε).app c) ∧
    (∀ y, ((post Φ).map S.ε).app c y = 0 → ∃ x, (S.d Φ 0).app c x = y) ∧
    ∀ a y, (S.d Φ a).app c y = 0 → ∃ x, (S.d Φ (a + 1)).app c x = y := by
  obtain ⟨s₀, s, h₁, h₂, h₃, h₄⟩ := S.ctr c
  have e₂ : ∀ a, Φ.map (TypeCat.ofHom (s a)) ≫ Φ.map ((S.f a (Fin.last _)).app c) = 𝟙 _ := fun a => by
    rw [← Φ.map_comp, ← Φ.map_id]; congr 1; ext x; exact h₂ a x
  refine ⟨fun y => ⟨Φ.map (TypeCat.ofHom s₀) y, ?_⟩, fun y hy => ⟨-Φ.map (TypeCat.ofHom (s 0)) y, ?_⟩,
    fun a y hy => ⟨(-1 : ℤ) ^ (a + 2) • Φ.map (TypeCat.ofHom (s (a + 1))) y, ?_⟩⟩
  · have : Φ.map (TypeCat.ofHom s₀) ≫ Φ.map (S.ε.app c) = 𝟙 _ := by
      rw [← Φ.map_comp, ← Φ.map_id]; congr 1; ext x; exact h₁ x
    exact congrArg (fun u => u y) this
  · have : Φ.map (TypeCat.ofHom (s 0)) ≫ (S.d Φ 0).app c =
        Φ.map (S.ε.app c) ≫ Φ.map (TypeCat.ofHom s₀) - 𝟙 _ := by
      rw [d_app, Fin.sum_univ_two, Preadditive.comp_add, Preadditive.comp_zsmul,
        Preadditive.comp_zsmul, ← e₂ 0, ← Φ.map_comp, ← Φ.map_comp (S.ε.app c)]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
      congr 2; ext x; exact h₃ x
    have e := congrArg (fun u => u y) this
    refine (map_neg _ _).trans ((congrArg Neg.neg e).trans (neg_eq_iff_eq_neg.2 ?_))
    refine Eq.trans ?_ (zero_sub y)
    exact congrArg (· - y) ((congrArg (Φ.map (TypeCat.ofHom s₀)) hy).trans (map_zero _))
  · have : Φ.map (TypeCat.ofHom (s (a + 1))) ≫ (S.d Φ (a + 1)).app c =
        (S.d Φ a).app c ≫ Φ.map (TypeCat.ofHom (s a)) + (-1 : ℤ) ^ (a + 2) • 𝟙 _ := by
      rw [d_app, d_app, Fin.sum_univ_castSucc, Preadditive.comp_add, Preadditive.comp_zsmul, e₂,
        Preadditive.comp_sum, Preadditive.sum_comp]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Φ.map_comp, ← Φ.map_comp]
      congr 2; ext x; exact h₄ a i x
    have e := congrArg (fun u => u y) this
    have e' := Eq.trans (congrArg (· + (-1 : ℤ) ^ (a + 2) • y)
      ((congrArg (Φ.map (TypeCat.ofHom (s a))) hy).trans (map_zero _))) (zero_add _)
    refine (map_zsmul _ _ _).trans ((congrArg ((-1 : ℤ) ^ (a + 2) • ·) (e.trans e')).trans ?_)
    rw [smul_smul, ← mul_pow]; simp
def res : Res C := Res.resolutionOfComplex (fun a => (post Φ).obj (S.X a)) ((post Φ).obj S.T) (S.d Φ)
  ((post Φ).map S.ε) (S.dε Φ) (S.dd Φ) (fun c => (S.ex Φ c).1) (fun c => (S.ex Φ c).2.1)
  fun a c => (S.ex Φ c).2.2 a
theorem res_d (a : ℕ) : (S.res Φ).d a = S.d Φ a := Res.resolutionOfComplex_d _ _ _ _ _ _ _ _ _ a
def resHom {Φ' : Type* ⥤ AddCommGrpCat.{1}} (S' : ContractibleSemisimplicialFunctor C') (G : C' ⥤ C)
    (x : ∀ a, (post Φ').obj (S'.X a) ⟶ G ⋙ (post Φ).obj (S.X a))
    (t : (post Φ').obj S'.T ⟶ G ⋙ (post Φ).obj S.T)
    (hx : ∀ a i, (post Φ').map (S'.f a i) ≫ x a = x (a + 1) ≫ G.whiskerLeft ((post Φ).map (S.f a i)))
    (ht : (post Φ').map S'.ε ≫ t = x 0 ≫ G.whiskerLeft ((post Φ).map S.ε)) :
    Res.Hom (S'.res Φ') ((S.res Φ).wh G) := Res.Hom.mk' x t ht fun a => by
  have e : ((S.res Φ).wh G).d a = (wh G).map (S.d Φ a) := congrArg (wh G).map (S.res_d Φ a)
  rw [res_d, e, d, d, Functor.map_sum]
  refine (Preadditive.sum_comp _ _ _).trans (Eq.trans ?_ (Preadditive.comp_sum _ _ _).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_zsmul]
  exact (Preadditive.zsmul_comp _ _ _).trans
    ((congrArg _ (hx a i)).trans (Preadditive.comp_zsmul _ _ _).symm)
end ContractibleSemisimplicialFunctor

def cechNerveTuples {h₀ h : C ⥤ Type v} (u : h₀ ⟶ h) (a : ℕ) : C ⥤ Type v where
  obj c := {y : Fin (a + 1) → h₀.obj c // ∀ i j, u.app c (y i) = u.app c (y j)}
  map g := TypeCat.ofHom fun y => ⟨fun i => h₀.map g (y.1 i), fun i j => by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, y.2 i j]⟩
  map_id c := by ext y i; exact h₀.map_id_apply _ _
  map_comp _ _ := by ext y i; exact h₀.map_comp_apply _ _ _
def nv {h₀ h : C ⥤ Type v} (u : h₀ ⟶ h) (hu : ∀ c, Surjective (u.app c)) : ContractibleSemisimplicialFunctor.{v} C where
  X := cechNerveTuples u
  T := h
  f _ j := ⟨fun _ => TypeCat.ofHom fun y => ⟨y.1 ∘ j.succAbove, fun _ _ => y.2 _ _⟩, fun _ _ _ => rfl⟩
  ε := ⟨fun c => TypeCat.ofHom fun y => u.app c (y.1 0), fun _ _ g => by
    ext y; exact NatTrans.naturality_apply u g _⟩
  ff _ _ _ e := by ext c y; exact Subtype.ext (funext fun k => congrArg y.1 (sA_sA e k))
  fε := by ext c y; exact y.2 _ _
  ctr c := by
    choose σ hσ using hu c
    have key : ∀ a (y : (cechNerveTuples u a).obj c) i,
        u.app c (Fin.snoc (α := fun _ => h₀.obj c) y.1 (σ (u.app c (y.1 0))) i) = u.app c (y.1 0) := by
      intro a y i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, hσ]
      · rw [Fin.snoc_castSucc]; exact y.2 _ _
    refine ⟨fun x => ⟨fun _ => σ x, fun _ _ => rfl⟩,
      fun a y => ⟨Fin.snoc (α := fun _ => h₀.obj c) y.1 (σ (u.app c (y.1 0))),
        fun i j => (key a y i).trans (key a y j).symm⟩, hσ, fun a y => Subtype.ext ?_,
      fun y => Subtype.ext ?_, fun a i y => Subtype.ext ?_⟩
    · funext k
      change Fin.snoc (α := fun _ => h₀.obj c) y.1 _ ((Fin.last _).succAbove k) = _
      rw [Fin.succAbove_last, Fin.snoc_castSucc]
    · funext k
      rw [Fin.fin_one_eq_zero k]; rfl
    · funext k
      change Fin.snoc (α := fun _ => h₀.obj c) y.1 _ (i.castSucc.succAbove k) =
        Fin.snoc (α := fun _ => h₀.obj c) (y.1 ∘ i.succAbove) (σ (u.app c (y.1 (i.succAbove 0)))) k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last, Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _), Fin.succ_last,
          Fin.snoc_last, y.2 0]
      · rw [Fin.snoc_castSucc, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc]; rfl
def nerve {h₀ h : C ⥤ Type} (u : h₀ ⟶ h) (hu : ∀ c, Surjective (u.app c)) : Res C := (nv u hu).res Φ₀
theorem nerve_Z {h₀ h : C ⥤ Type} (u : h₀ ⟶ h) (hu) : (nerve u hu).Z 0 = FreeAbelianFunctor.obj h := rfl
theorem nerve_X {h₀ h : C ⥤ Type} (u : h₀ ⟶ h) (hu a) : (nerve u hu).X a = FreeAbelianFunctor.obj (cechNerveTuples u a) := rfl
def cechNerveMap {h₀ h : C ⥤ Type v} {k₀ k : C' ⥤ Type v} (u : h₀ ⟶ h) (u' : k₀ ⟶ k) (G : C' ⥤ C)
    (x : k₀ ⟶ G ⋙ h₀) (t : k ⟶ G ⋙ h) (e : u' ≫ t = x ≫ G.whiskerLeft u) (a : ℕ) :
    cechNerveTuples u' a ⟶ G ⋙ cechNerveTuples u a where
  app c := TypeCat.ofHom fun y => ⟨fun i => x.app c (y.1 i), fun i j =>
    (congrArg (fun w => w.app c (y.1 i)) e).symm.trans
      ((congrArg (t.app c) (y.2 i j)).trans (congrArg (fun w => w.app c (y.1 j)) e))⟩
  naturality _ _ g := by ext y; exact Subtype.ext (funext fun i => NatTrans.naturality_apply x g _)
def nerveResolutionHom (Φ : Type v ⥤ AddCommGrpCat.{1}) {h₀ h : C ⥤ Type v} {k₀ k : C' ⥤ Type v} (u : h₀ ⟶ h) (hu)
    (u' : k₀ ⟶ k) (hu') (G : C' ⥤ C) (x : k₀ ⟶ G ⋙ h₀) (t : k ⟶ G ⋙ h)
    (e : u' ≫ t = x ≫ G.whiskerLeft u) : Res.Hom ((nv u' hu').res Φ) (((nv u hu).res Φ).wh G) :=
  (nv u hu).resHom Φ (nv u' hu') G (fun a => (post Φ).map (cechNerveMap u u' G x t e a)) ((post Φ).map t)
    (fun a i => ((post Φ).map_comp _ _).symm.trans
      ((post Φ).map_comp (cechNerveMap u u' G x t e (a + 1)) (G.whiskerLeft ((nv u hu).f a i))))
    (((post Φ).map_comp _ _).symm.trans (Eq.trans (congrArg _ (by
      ext c y; exact congrArg (fun w => w.app c (y.1 0)) e))
      ((post Φ).map_comp (cechNerveMap u u' G x t e 0) (G.whiskerLeft (nv u hu).ε))))
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {R : Type} [CommRing R]
def z1Lift {h : C ⥤ Type 1} {Y : Fab C} (φ : ∀ c, h.obj c → Y.obj c)
    (e : ∀ {c c'} (g : c ⟶ c') y, φ c' (h.map g y) = Y.map g (φ c y)) : Z1.obj h ⟶ Y where
  app c := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (φ c))
  naturality c c' g := AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun y => by
    change FreeAbelianGroup.lift (φ c') (FreeAbelianGroup.map _ (.of y)) =
      Y.map g (FreeAbelianGroup.lift (φ c) (.of y))
    rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of]
    exact e g y)
theorem z1Lift_of {h : C ⥤ Type 1} {Y : Fab C} (φ : ∀ c, h.obj c → Y.obj c) (e c y) :
    (z1Lift φ e).app c (FreeAbelianGroup.of y) = φ c y := FreeAbelianGroup.lift_apply_of _ _
theorem z1_ext {h : C ⥤ Type 1} {Y : Fab C} {u v : Z1.obj h ⟶ Y}
    (e : ∀ c y, u.app c (FreeAbelianGroup.of y) = v.app c (FreeAbelianGroup.of y)) : u = v :=
  NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ (e c)))
theorem z1_nat {h : C ⥤ Type 1} {Y : Fab C} (u : Z1.obj h ⟶ Y) {c c'} (g : c ⟶ c') (y) :
    u.app c' (FreeAbelianGroup.of (h.map g y)) = Y.map g (u.app c (FreeAbelianGroup.of y)) :=
  NatTrans.naturality_apply u g (FreeAbelianGroup.of y)
section
variable {h h' : C ⥤ Type 1} {F F' : C ⥤ ModuleCat.{0} R}
theorem FunctorExtGroup.hom_map {P : Fab C} (a : F ⟶ F') (x : FunctorExtGroup P F 0) :
    FunctorExtGroup.hom (FunctorExtGroup.map a x) = FunctorExtGroup.hom x ≫ (ab R).map a := by
  obtain ⟨u, rfl⟩ := FunctorExtGroup.hom.symm.surjective x
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply]
  exact Ext.mk₀_comp_mk₀ _ _
theorem FunctorExtGroup.functorExtGroup_hom_pullback {P P' : Fab C} (a : P' ⟶ P) (x : FunctorExtGroup P F 0) :
    FunctorExtGroup.hom (FunctorExtGroup.pb a x) = a ≫ FunctorExtGroup.hom x := by
  obtain ⟨u, rfl⟩ := FunctorExtGroup.hom.symm.surjective x
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply]
  exact Ext.mk₀_comp_mk₀ _ _
theorem FunctorExtGroup.hom_res {P : Fab C} (G : C' ⥤ C) (x : FunctorExtGroup P F 0) :
    FunctorExtGroup.hom (FunctorExtGroup.res G x) = G.whiskerLeft (FunctorExtGroup.hom x) := by
  obtain ⟨u, rfl⟩ := FunctorExtGroup.hom.symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (FunctorExtGroup.hom (F := G ⋙ F)) (extWhiskerHom_mk_zero G u)).trans
    ((FunctorExtGroup.hom (F := G ⋙ F)).apply_symm_apply (G.whiskerLeft u))
def FunctorExtGroup.ev (c : C) (y : h.obj c) : FunctorExtGroup (Z1.obj h) F 0 →ₗ[R] F.obj c where
  toFun x := ((FunctorExtGroup.hom x).app c (FreeAbelianGroup.of y)).down
  map_add' x x' := by rw [map_add]; rfl
  map_smul' r x := by rw [FunctorExtGroup.smul_def, FunctorExtGroup.hom_map]; rfl
theorem FunctorExtGroup.ev_nat {c c'} (g : c ⟶ c') (y : h.obj c) (x : FunctorExtGroup (Z1.obj h) F 0) :
    FunctorExtGroup.ev c' (h.map g y) x = F.map g (FunctorExtGroup.ev c y x) := congrArg ULift.down (z1_nat (FunctorExtGroup.hom x) g y)
theorem FunctorExtGroup.ev_ext {x x' : FunctorExtGroup (Z1.obj h) F 0} (e : ∀ c y, FunctorExtGroup.ev c y x = FunctorExtGroup.ev c y x') : x = x' :=
  FunctorExtGroup.hom.injective (z1_ext fun c y => ULift.ext _ _ (e c y))
theorem FunctorExtGroup.ev_map (a : F ⟶ F') (c y) (x : FunctorExtGroup (Z1.obj h) F 0) :
    FunctorExtGroup.ev c y (FunctorExtGroup.map a x) = a.app c (FunctorExtGroup.ev c y x) := by
  change ((FunctorExtGroup.hom _).app c _).down = _
  rw [FunctorExtGroup.hom_map]; rfl
theorem FunctorExtGroup.functorExtGroup_eval_pullback (a : h' ⟶ h) (c y) (x : FunctorExtGroup (Z1.obj h) F 0) :
    FunctorExtGroup.ev c y (FunctorExtGroup.pb (Z1.map a) x) = FunctorExtGroup.ev c (a.app c y) x := by
  change ((FunctorExtGroup.hom _).app c _).down = _
  rw [FunctorExtGroup.functorExtGroup_hom_pullback]; rfl
theorem FunctorExtGroup.ev_res (G : C' ⥤ C) (c y) (x : FunctorExtGroup (Z1.obj h) F 0) :
    FunctorExtGroup.ev (h := G ⋙ h) c y (FunctorExtGroup.res G x) = FunctorExtGroup.ev (G.obj c) y x :=
  congrArg (fun u : Z1.obj (G ⋙ h) ⟶ (ab R).obj (G ⋙ F) =>
    ULift.down (u.app c (FreeAbelianGroup.of y))) (FunctorExtGroup.hom_res G x)
def FunctorExtGroup.mk0 (φ : ∀ c, h.obj c → F.obj c)
    (e : ∀ {c c'} (g : c ⟶ c') y, φ c' (h.map g y) = F.map g (φ c y)) : FunctorExtGroup (Z1.obj h) F 0 :=
  FunctorExtGroup.hom.symm (z1Lift (Y := (ab R).obj F) (fun c y => ULift.up (φ c y))
    fun g y => congrArg ULift.up (e g y))
theorem FunctorExtGroup.ev_mk0 (φ : ∀ c, h.obj c → F.obj c) (e c y) : FunctorExtGroup.ev c y (FunctorExtGroup.mk0 φ e) = φ c y := by
  change ((FunctorExtGroup.hom (FunctorExtGroup.hom.symm _)).app c _).down = _
  rw [AddEquiv.apply_symm_apply]
  exact congrArg ULift.down (z1Lift_of (Y := (ab R).obj F) (fun c y => ULift.up (φ c y)) _ c y)
structure Bas (h : C ⥤ Type 1) where
  I : Type 1
  o : I → C
  y : ∀ i, h.obj (o i)
  bij : ∀ c, Bijective fun z : Σ i, (o i ⟶ c) => h.map z.2 (y z.1)
theorem Bas.fam (b : Bas h) {Y : C ⥤ Type 1} (v : ∀ i, Y.obj (b.o i)) : ∃ φ : ∀ c, h.obj c → Y.obj c,
    (∀ {c c'} (g : c ⟶ c') y, φ c' (h.map g y) = Y.map g (φ c y)) ∧ ∀ i, φ _ (b.y i) = v i := by
  let e := fun c => Equiv.ofBijective _ (b.bij c)
  have k : ∀ c i (g : b.o i ⟶ c), (e c).symm (h.map g (b.y i)) = ⟨i, g⟩ :=
    fun c i g => (e c).symm_apply_apply ⟨i, g⟩
  refine ⟨fun c y => Y.map ((e c).symm y).2 (v _), fun {c c'} g y => ?_, fun i => ?_⟩
  · obtain ⟨⟨i, f⟩, rfl⟩ := (b.bij c).2 y
    dsimp only
    rw [← h.map_comp_apply, k, k, Y.map_comp_apply]
  · dsimp only
    rw [← h.map_id_apply _ (b.y i), k, Y.map_id_apply]
theorem Bas.ext (b : Bas h) {Y : Fab C} {u v : Z1.obj h ⟶ Y}
    (e : ∀ i, u.app _ (FreeAbelianGroup.of (b.y i)) = v.app _ (FreeAbelianGroup.of (b.y i))) :
    u = v := z1_ext fun c y => by
  obtain ⟨⟨i, f⟩, rfl⟩ := (b.bij c).2 y
  exact (z1_nat u f _).trans ((congrArg _ (e i)).trans (z1_nat v f _).symm)
theorem Bas.lift (b : Bas h) {Y : Fab C} (v : ∀ i, Y.obj (b.o i)) :
    ∃ u : Z1.obj h ⟶ Y, ∀ i, u.app _ (FreeAbelianGroup.of (b.y i)) = v i := by
  obtain ⟨φ, e, e'⟩ := b.fam (Y := Y ⋙ forget _) v
  exact ⟨z1Lift φ e, fun i => (z1Lift_of φ e _ _).trans (e' i)⟩
theorem Bas.proj (b : Bas h) : Projective (Z1.obj h) := ⟨fun {E X} f e _ => by
  choose v hv using fun i => (epi_iff_app e).1 inferInstance _ (f.app _ (FreeAbelianGroup.of (b.y i)))
  obtain ⟨u, hu⟩ := b.lift v
  exact ⟨u, b.ext fun i => (congrArg (e.app _) (hu i)).trans (hv i)⟩⟩
def Bas.eqv (b : Bas h) (F : C ⥤ ModuleCat.{0} R) : FunctorExtGroup (Z1.obj h) F 0 ≃ₗ[R] ∀ i, F.obj (b.o i) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => FunctorExtGroup.ev _ (b.y i))
    ⟨fun _ _ e => FunctorExtGroup.hom.injective (b.ext fun i => ULift.ext _ _ (congrFun e i)), fun v => by
      obtain ⟨u, hu⟩ := b.lift (Y := (ab R).obj F) fun i => ULift.up (v i)
      refine ⟨FunctorExtGroup.hom.symm u, funext fun i => ?_⟩
      change ((FunctorExtGroup.hom (FunctorExtGroup.hom.symm u)).app _ _).down = _
      rw [AddEquiv.apply_symm_apply, hu]⟩
theorem Bas.eqv_apply (b : Bas h) (x : FunctorExtGroup (Z1.obj h) F 0) (i) : b.eqv F x i = FunctorExtGroup.ev _ (b.y i) x := rfl
end
def Fr {I : Type 1} (o : I → C) : C ⥤ Type 1 where
  obj c := Σ i, (o i ⟶ c)
  map g := TypeCat.ofHom fun z => ⟨z.1, z.2 ≫ g⟩
  map_id c := by ext z <;> simp
  map_comp _ _ := by ext z <;> simp
def Fr.bas {I : Type 1} (o : I → C) : Bas (Fr o) := ⟨I, o, fun i => ⟨i, 𝟙 _⟩, fun c => by
  have : (fun z : Σ i, (o i ⟶ c) => (Fr o).map z.2 (⟨z.1, 𝟙 _⟩ : (Fr o).obj (o z.1))) = id :=
    funext fun z => congrArg (Sigma.mk z.1) (Category.id_comp _)
  exact this ▸ bijective_id⟩
def Bas.corep {h : C ⥤ Type} (c₀ : C) (y₀ : h.obj c₀)
    (e : ∀ c, Bijective fun g : c₀ ⟶ c => h.map g y₀) :
    Bas (h ⋙ CategoryTheory.uliftFunctor.{1}) := ⟨PUnit, fun _ => c₀, fun _ => ⟨y₀⟩, fun c =>
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ k => congrArg (Sigma.mk PUnit.unit) ((e c).1 (congrArg ULift.down k)),
    fun y => ((e c).2 y.down).elim fun g k => ⟨⟨⟨⟩, g⟩, congrArg ULift.up k⟩⟩⟩
instance : EnoughProjectives (Fab C) := ⟨fun P => by
  let o : (Σ c, P.obj c) → C := fun i => i.1
  obtain ⟨u, hu⟩ := (Fr.bas o).lift (Y := P) fun i => i.2
  exact ⟨{ p := _, projective := (Fr.bas o).proj, f := u
           epi := (epi_iff_app u).2 fun c y => ⟨_, hu ⟨c, y⟩⟩ }⟩⟩
def Res.standardSyzygy (P : Fab C) : ℕ → Fab C
  | 0 => P
  | a + 1 => objectwiseKernel (Projective.π (standardSyzygy P a))
def Res.std (P : Fab C) : Res C where
  Z := Res.standardSyzygy P
  X a := Projective.over (Res.standardSyzygy P a)
  π _ := Projective.π _
  ι _ := kerι _
  w _ := by ext c x; exact x.2
  ex _ := shortExact_of _ _ _ (fun _ => Subtype.val_injective) ((epi_iff_app _).1 inferInstance)
    fun _ y e => ⟨⟨y, e⟩, rfl⟩
theorem Res.std_proj (P : Fab C) : (Res.std P).Proj := fun a => Projective.projective_over (Res.standardSyzygy P a)
variable (C) in
abbrev ptF : C ⥤ Type := (Functor.const C).obj PUnit
abbrev fc {a b : ℕ} (f : Fin a →o Fin b) : Fin a ⥤ Fin b := f.monotone.functor
variable (C) in
def barChainFunctor (a : ℕ) : C ⥤ Type 1 where
  obj c := Σ s : Fin (a + 1) ⥤ C, (s ⟶ (Functor.const _).obj c)
  map g := TypeCat.ofHom fun z => ⟨z.1, z.2 ≫ (Functor.const _).map g⟩
  map_id c := by ext z <;> simp
  map_comp _ _ := by ext z <;> simp
variable (C) in
def barChainRestrict {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : barChainFunctor C b ⟶ barChainFunctor C a where
  app _ := TypeCat.ofHom fun z => ⟨fc f ⋙ z.1, ⟨fun i => z.2.app (f i), fun _ _ g =>
    z.2.naturality ((fc f).map g)⟩⟩
  naturality _ _ _ := rfl
abbrev cf {a : ℕ} (i : Fin (a + 2)) : Fin (a + 1) →o Fin (a + 2) := (Fin.succAboveOrderEmb i).toOrderHom
def barChainOverLast {a : ℕ} (s : Fin (a + 1) ⥤ C) : (barChainFunctor C a).obj (s.obj (Fin.last a)) :=
  ⟨s, ⟨fun i => s.map (homOfLE i.le_last), fun _ _ _ =>
    (s.map_comp _ _).symm.trans (Category.comp_id _).symm⟩⟩
def barBas (a : ℕ) : Bas (barChainFunctor C a) := ⟨Fin (a + 1) ⥤ C, fun s => s.obj (Fin.last a), barChainOverLast, fun c => by
  refine bijective_iff_has_inverse.2 ⟨fun z => ⟨z.1, z.2.app (Fin.last a)⟩, fun z => ?_, fun z => ?_⟩
  · exact congrArg (Sigma.mk z.1) ((congrArg (· ≫ z.2) (z.1.map_id _)).trans (Category.id_comp _))
  · exact congrArg (Sigma.mk z.1) (NatTrans.ext (funext fun i =>
      (z.2.naturality (homOfLE i.le_last)).trans (Category.comp_id _)))⟩
def barCochainFace (F : C ⥤ ModuleCat.{0} R) (a : ℕ) (j : Fin (a + 2)) :
    (∀ s : Fin (a + 1) ⥤ C, F.obj (s.obj (Fin.last a))) →ₗ[R]
      ∀ s : Fin (a + 2) ⥤ C, F.obj (s.obj (Fin.last (a + 1))) :=
  LinearMap.pi fun s => (F.map (s.map (homOfLE (Fin.le_last (j.succAbove (Fin.last a)))))).hom ∘ₗ
    LinearMap.proj (fc (cf j) ⋙ s)
theorem barCochainFace_apply (F : C ⥤ ModuleCat.{0} R) (a j x s) : barCochainFace F a j x s =
    F.map (s.map (homOfLE (Fin.le_last (j.succAbove (Fin.last a))))) (x (fc (cf j) ⋙ s)) := rfl
theorem barCochainFace_barCochainFace (F : C ⥤ ModuleCat.{0} R) (n) (i j : Fin (n + 2)) (e : i ≤ j) (x) :
    barCochainFace F (n + 1) j.succ (barCochainFace F n i x) = barCochainFace F (n + 1) i.castSucc (barCochainFace F n j x) := by
  funext s
  have key : ∀ (f f' : Fin (n + 1) →o Fin (n + 3)) (_ : f = f') (S S' T : Fin (n + 3))
      (a : f (Fin.last n) ⟶ S) (b : S ⟶ T) (a' : f' (Fin.last n) ⟶ S') (b' : S' ⟶ T),
      F.map (s.map b) (F.map (s.map a) (x (fc f ⋙ s))) =
        F.map (s.map b') (F.map (s.map a') (x (fc f' ⋙ s))) := by
    rintro t _ rfl S S' T a b a' b'
    refine (F.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (F.map_comp_apply _ _ _))
    rw [← s.map_comp, ← s.map_comp, Subsingleton.elim (a ≫ b) (a' ≫ b')]
  rw [barCochainFace_apply, barCochainFace_apply, barCochainFace_apply, barCochainFace_apply]
  exact key ((cf j.succ).comp (cf i)) ((cf i.castSucc).comp (cf j))
    (OrderHom.ext _ _ (funext (sA_sA e))) _ _ _ _ _ _ _
def barCochainComplex (F : C ⥤ ModuleCat.{0} R) : Cx.{1} R :=
  Cx.alt (fun a => ∀ s : Fin (a + 1) ⥤ C, F.obj (s.obj (Fin.last a))) (barCochainFace F) (barCochainFace_barCochainFace F)
def barToNerve {h₀ : C ⥤ Type} (u : h₀ ⟶ ptF C) (ρ : ∀ c, h₀.obj c) (a : ℕ) :
    barChainFunctor C a ⟶ cechNerveTuples u a ⋙ CategoryTheory.uliftFunctor.{1} where
  app _ := TypeCat.ofHom fun z => ⟨⟨fun i => h₀.map (z.2.app i) (ρ _), fun _ _ => rfl⟩⟩
  naturality _ _ g := by
    ext z; exact congrArg ULift.up (Subtype.ext (funext fun i => h₀.map_comp_apply _ _ _))
def IsTot {hX : C ⥤ Type} {k' : hX.Elements ⥤ Type} {k : C ⥤ Type}
    (η : k' ⟶ CategoryOfElements.π hX ⋙ k) : Prop :=
  ∀ c : C, Bijective (β := k.obj c) fun z : Σ x : hX.obj c, k'.obj (CategoryTheory.Functor.Elements.mk (obj := c) ( x)) => η.app (CategoryTheory.Functor.Elements.mk (obj := c) ( z.1)) z.2
def finsuppInclusion (F : C ⥤ ModuleCat.{0} R) {J : Type} (j : J) : F ⟶ F ⋙ sf R J where
  app _ := ModuleCat.ofHom (Finsupp.lsingle j)
  naturality _ _ g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (Finsupp.mapRange_single (hf := map_zero (F.map g).hom)).symm
def FunctorExtGroup.sum (P : Fab C) (F : C ⥤ ModuleCat.{0} R) (J : Type) (q : ℕ) :
    (J →₀ FunctorExtGroup P F q) →ₗ[R] FunctorExtGroup P (F ⋙ sf R J) q := Finsupp.lsum R fun j => FunctorExtGroup.map (finsuppInclusion F j)
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian Function
namespace PerfectRingCohomology.K
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {S : Type} [CommRing S] {S' : Type} [CommRing S']
variable {h₀ h : C ⥤ Type} (u : h₀ ⟶ h) (hu : ∀ c, Surjective (u.app c))
abbrev ev {k : C ⥤ Type} {F : C ⥤ ModuleCat.{0} S} (c : C) (z : k.obj c) :
    FunctorExtGroup (FreeAbelianFunctor.obj k) F 0 →ₗ[S] F.obj c := FunctorExtGroup.ev (h := k ⋙ uliftFunctor.{1}) c (ULift.up z)
theorem ev_ext {k : C ⥤ Type} {F : C ⥤ ModuleCat.{0} S} {x y : FunctorExtGroup (FreeAbelianFunctor.obj k) F 0}
    (e : ∀ c z, ev c z x = ev c z y) : x = y :=
  FunctorExtGroup.ev_ext (h := k ⋙ uliftFunctor.{1}) fun c z => e c z.down
theorem eval_pullback_freeAbelianFunctor_map {k k' : C ⥤ Type} {F : C ⥤ ModuleCat.{0} S} (a : k' ⟶ k) (c z) (x : FunctorExtGroup (FreeAbelianFunctor.obj k) F 0) :
    ev c z (FunctorExtGroup.pb (FreeAbelianFunctor.map a) x) = ev c (a.app c z) x :=
  FunctorExtGroup.functorExtGroup_eval_pullback (h := k ⋙ uliftFunctor.{1}) (h' := k' ⋙ uliftFunctor.{1})
    (Functor.whiskerRight a uliftFunctor.{1}) c _ x
def fc {a : ℕ} {c : C} (z : (cechNerveTuples u (a + 1)).obj c) (i : Fin (a + 2)) : (cechNerveTuples u a).obj c :=
  ⟨z.1 ∘ i.succAbove, fun _ _ => z.2 _ _⟩
def cechNerveFace {a : ℕ} (i : Fin (a + 2)) : cechNerveTuples u (a + 1) ⟶ cechNerveTuples u a :=
  ⟨fun _ => TypeCat.ofHom fun y => fc u y i, fun _ _ _ => rfl⟩
theorem nerve_row_d_eq_sum_pullback (F : C ⥤ ModuleCat.{0} S) (q a : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u a)) F q) :
    (((nerve u hu).resolutionCouple F).row q).d a x =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • FunctorExtGroup.pb (FreeAbelianFunctor.map (cechNerveFace u i)) x := by
  let Ψ : (FreeAbelianFunctor.obj (cechNerveTuples u (a + 1)) ⟶ FreeAbelianFunctor.obj (cechNerveTuples u a)) →+ FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u (a + 1))) F q :=
    AddMonoidHom.mk' (fun v => FunctorExtGroup.pb v x) fun v w =>
      (congrArg (Ext.comp · x (zero_add q)) (Ext.mk₀_add v w)).trans (Ext.add_comp _ _ _ _)
  refine ((nerve u hu).resolutionCouple_row_d F q a x).trans ?_
  refine (congrArg (fun v => FunctorExtGroup.pb v x) ((nv u hu).res_d Φ₀ a)).trans ?_
  change Ψ ((nv u hu).d Φ₀ a) = _
  rw [ContractibleSemisimplicialFunctor.d]
  refine (map_sum Ψ _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul Ψ _ _)
theorem ev_d (F : C ⥤ ModuleCat.{0} S) (a : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (cechNerveTuples u a)) F 0) (c z) :
    ev (k := cechNerveTuples u (a + 1)) c z ((((nerve u hu).resolutionCouple F).row 0).d a x) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • ev c (fc u z i) x := by
  rw [nerve_row_d_eq_sum_pullback, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (eval_pullback_freeAbelianFunctor_map _ _ _ _)
def Cl (F : C ⥤ ModuleCat.{0} S) (d : ℕ) (φ : ∀ c, (cechNerveTuples u d).obj c → F.obj c)
    (x : FunctorExtGroup (FreeAbelianFunctor.obj h) F d) : Prop :=
  ∃ e : ((nerve u hu).resolutionCouple F).E 0 d, ((nerve u hu).resolutionCouple F).D d 0 d (zero_add d) e = x ∧
    ∀ c z, ev (k := cechNerveTuples u d) c z (((nerve u hu).resolutionCouple F).r 0 d e) = φ c z
def Nat {k : C ⥤ Type} (F : C ⥤ ModuleCat.{0} S) (φ : ∀ c, k.obj c → F.obj c) : Prop :=
  ∀ ⦃c c'⦄ (g : c ⟶ c') z, φ c' (k.map g z) = F.map g (φ c z)
variable {u hu} {F F' : C ⥤ ModuleCat.{0} S} {d : ℕ}
theorem Nat.ex {k : C ⥤ Type} {φ : ∀ c, k.obj c → F.obj c} (n : Nat F φ) :
    ∃ x : FunctorExtGroup (FreeAbelianFunctor.obj k) F 0, ∀ c z, ev c z x = φ c z :=
  ⟨FunctorExtGroup.mk0 (h := k ⋙ uliftFunctor.{1}) (fun c z => φ c z.down) fun g z => n g z.down,
    fun c _ => FunctorExtGroup.ev_mk0 _ _ c _⟩
variable {φ φ' : ∀ c, (cechNerveTuples u d).obj c → F.obj c} {x x' : FunctorExtGroup (FreeAbelianFunctor.obj h) F d}
variable (hu) in
theorem Cl.ex (n : Nat F φ)
    (k : ∀ c (z : (cechNerveTuples u (d + 1)).obj c), ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • φ c (fc u z i) = 0) :
    ∃ x, Cl u hu F d φ x := by
  obtain ⟨y, hy⟩ := n.ex
  have : y ∈ (((nerve u hu).resolutionCouple F).row 0).Z d := ev_ext (k := cechNerveTuples u (d + 1)) fun c z => by
    refine (ev_d u hu F d y c z).trans ?_
    simp only [hy]
    exact (k c z).trans (map_zero _).symm
  obtain ⟨e, he⟩ := (((nerve u hu).resolutionCouple F).cyc d).surjective ⟨y, this⟩
  exact ⟨_, e, rfl, fun c z => (congrArg (fun t => ev (k := cechNerveTuples u d) c z t.1) he).trans (hy c z)⟩
theorem Cl.congr (a : Cl u hu F d φ x) (e : ∀ c z, φ c z = φ' c z) : Cl u hu F d φ' x :=
  a.imp fun _ b => ⟨b.1, fun c z => (b.2 c z).trans (e c z)⟩
theorem Cl.uniq (a : Cl u hu F d φ x) (b : Cl u hu F d φ x') : x = x' := by
  obtain ⟨e, rfl, a⟩ := a
  obtain ⟨e', rfl, b⟩ := b
  rw [((nerve u hu).resolutionCouple F).inj d (ev_ext (k := cechNerveTuples u d) fun c z => (a c z).trans (b c z).symm)]
theorem Cl.zero : Cl u hu F d (fun _ _ => 0) 0 :=
  ⟨0, map_zero _, fun c z => by rw [map_zero]; exact map_zero _⟩
theorem Cl.add (a : Cl u hu F d φ x) (b : Cl u hu F d φ' x') :
    Cl u hu F d (fun c z => φ c z + φ' c z) (x + x') := by
  obtain ⟨e, rfl, a⟩ := a
  obtain ⟨e', rfl, b⟩ := b
  exact ⟨e + e', map_add _ _ _, fun c z => by
    beta_reduce; rw [map_add, ← a, ← b]; exact map_add (ev (k := cechNerveTuples u d) c z) _ _⟩
theorem Cl.smul (a : Cl u hu F d φ x) (s : S) : Cl u hu F d (fun c z => s • φ c z) (s • x) := by
  obtain ⟨e, rfl, a⟩ := a
  exact ⟨s • e, map_smul _ _ _, fun c z => by
    beta_reduce; rw [map_smul, ← a]; exact map_smul (ev (k := cechNerveTuples u d) c z) _ _⟩
theorem Cl.cob {φ : ∀ c, (cechNerveTuples u (d + 1)).obj c → F.obj c} {x} (a : Cl u hu F (d + 1) φ x)
    {ψ : ∀ c, (cechNerveTuples u d).obj c → F.obj c} (n : Nat F ψ)
    (k : ∀ c z, φ c z = ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • ψ c (fc u z i)) : x = 0 := by
  obtain ⟨e, rfl, a⟩ := a
  obtain ⟨y, hy⟩ := n.ex
  refine Couple.D_B _ _ ⟨y, ((nerve u hu).resolutionCouple F).inj _ (ev_ext (k := cechNerveTuples u (d + 1)) fun c z => ?_)⟩
  refine (ev_d u hu F d y c z).trans ?_
  simp only [hy]
  exact (k c z).symm.trans (a c z).symm
theorem Cl.isEdgeClass_mapSemilinear (a : Cl u hu F d φ x) {G : C ⥤ ModuleCat.{0} S'} {σ : S →+* S'}
    (m : (ab S).obj F ⟶ (ab S').obj G) (hm : Semi σ m) :
    Cl u hu G d (fun c z => (m.app c ⟨φ c z⟩).down) (FunctorExtGroup.semilinearMap₂ m hm x) := by
  obtain ⟨e, rfl, a⟩ := a
  let Φ := (nerve u hu).resolutionCoupleMapSemilinear m hm
  refine ⟨Φ.e 0 d e, (Φ.D _ _ _ _ _).symm, fun c z => ?_⟩
  beta_reduce; rw [← Φ.hr, ← a]
  generalize ((nerve u hu).resolutionCouple F).r 0 d e = y
  obtain ⟨v, rfl⟩ := (FunctorExtGroup.hom (P := FreeAbelianFunctor.obj (cechNerveTuples u d)) (F := F)).symm.surjective y
  have : Φ.f 0 d (FunctorExtGroup.hom.symm v) = (FunctorExtGroup.hom (P := FreeAbelianFunctor.obj (cechNerveTuples u d)) (F := G)).symm (v ≫ m) :=
    Ext.mk₀_comp_mk₀ _ _
  refine (congrArg (ev (k := cechNerveTuples u d) c z) this).trans ?_
  change ((FunctorExtGroup.hom (FunctorExtGroup.hom.symm _)).app c _).down = (m.app c ((FunctorExtGroup.hom (FunctorExtGroup.hom.symm _)).app c _)).down
  erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; rfl
theorem Cl.map (a : Cl u hu F d φ x) (m : F ⟶ F') :
    Cl u hu F' d (fun c z => m.app c (φ c z)) (FunctorExtGroup.map m x) := by
  obtain ⟨e, rfl, a⟩ := a
  let Φ := (nerve u hu).coupleMapLinear m
  refine ⟨Φ.e 0 d e, (Φ.D _ _ _ _ _).symm, fun c z => ?_⟩
  beta_reduce; rw [← Φ.hr, ← a]
  exact FunctorExtGroup.ev_map (h := cechNerveTuples u d ⋙ uliftFunctor.{1}) m c _ _
theorem Cl.res (a : Cl u hu F d φ x) {k₀ k : C' ⥤ Type} (v : k₀ ⟶ k) (hv) (G : C' ⥤ C)
    (s : k₀ ⟶ G ⋙ h₀) (t : k ⟶ G ⋙ h) (e : v ≫ t = s ≫ G.whiskerLeft u) :
    Cl v hv (G ⋙ F) d (fun c z => φ _ ((cechNerveMap u v G s t e d).app c z))
      (FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (FreeAbelianFunctor.map t) (FunctorExtGroup.res G x)) := by
  obtain ⟨y, rfl, a⟩ := a
  let Φ : Couple.Hom (RingHom.id S) ((nerve u hu).resolutionCouple F) ((nerve v hv).resolutionCouple (G ⋙ F)) :=
    ((nerve u hu).resolutionCoupleRestrict G F).comp ((nerveResolutionHom Φ₀ u hu v hv G s t e).resolutionCouplePullback (G ⋙ F))
  refine ⟨Φ.e 0 d y, (Φ.D _ _ _ _ _).symm, fun c z => ?_⟩
  beta_reduce; rw [← Φ.hr, ← a]
  exact (eval_pullback_freeAbelianFunctor_map (k := G ⋙ cechNerveTuples u d) (cechNerveMap u v G s t e d) c z _).trans
    (FunctorExtGroup.ev_res (h := cechNerveTuples u d ⋙ uliftFunctor.{1}) G c _ _)
theorem Cl.pb (a : Cl u hu F d φ x) {k₀ k : C ⥤ Type} (v : k₀ ⟶ k) (hv)
    (s : k₀ ⟶ h₀) (t : k ⟶ h) (e : v ≫ t = s ≫ u) :
    Cl v hv F d (fun c z => φ _ ((cechNerveMap u v (𝟭 C) s t e d).app c z)) (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x) := by
  obtain ⟨y, rfl, a⟩ := a
  let φ₀ := nerveResolutionHom Φ₀ u hu v hv (𝟭 C) s t e
  let φ₁ : Res.Hom (nerve v hv) (nerve u hu) := ⟨φ₀.x, φ₀.z, φ₀.hπ, φ₀.hι⟩
  let Φ := φ₁.resolutionCouplePullback F
  refine ⟨Φ.e 0 d y, (Φ.D _ _ _ _ _).symm, fun c z => ?_⟩
  beta_reduce; rw [← Φ.hr, ← a]
  exact eval_pullback_freeAbelianFunctor_map (k := cechNerveTuples u d) (cechNerveMap u v (𝟭 C) s t e d) c z _
theorem Cl.ref (a : Cl u hu F d φ x) {k₀ : C ⥤ Type} (v : k₀ ⟶ h) (hv) (s : k₀ ⟶ h₀) (e : v = s ≫ u) :
    Cl v hv F d (fun c z => φ _ ((cechNerveMap u v (𝟭 C) s (𝟙 h) ((Category.comp_id _).trans e) d).app c z)) x := by
  have := a.pb v hv s (𝟙 h) ((Category.comp_id _).trans e)
  rwa [FreeAbelianFunctor.map_id, FunctorExtGroup.pullback_id₂] at this
end
end PerfectRingCohomology.K
end
