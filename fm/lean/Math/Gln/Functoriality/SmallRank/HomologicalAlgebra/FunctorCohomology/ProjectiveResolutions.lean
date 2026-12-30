import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.BarResolution
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {σ : R →+* R'}
namespace Res
variable (r : Res C) (F : C ⥤ ModuleCat.{0} R)
def cls : ∀ a, Ext.{2} (r.Z 0) (r.Z a) a
  | 0 => Ext.mk₀ (𝟙 _)
  | a + 1 => (cls a).comp (r.ex a).extClass rfl
theorem D_eq (a : ℕ) : ∀ q n (h : q + a = n) (x : FunctorExtGroup (r.Z a) F q),
    (r.resolutionCouple F).D a q n h x = FunctorExtGroup.pre (r.cls a) ((add_comm a q).trans h) x := by
  induction a with
  | zero => rintro q _ rfl x; exact (FunctorExtGroup.pullback_id₂ x).symm
  | succ a ih =>
    intro q n h x
    exact (ih (q + 1) n (by omega) _).trans
      (Ext.comp_assoc (r.cls a) (r.ex a).extClass x rfl (add_comm 1 q) (by omega)).symm
variable {r}
def Proj.eqv (h : r.Proj) (q : ℕ) : ((r.resolutionCouple F).row 0).H q ≃ₗ[R] FunctorExtGroup (r.Z 0) F q :=
  LinearEquiv.ofBijective ((r.resolutionCouple F).edge q)
    ((r.resolutionCouple F).edge_bij (fun _ a x => have := h a; FunctorExtGroup.proj (P := r.X a) x) q)
variable (r) {F} {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃}
theorem D_δ (h : FunctorShortExact f g) (a : ℕ) (e : FunctorExtGroup (r.Z a) F₃ 0) (e' : FunctorExtGroup (r.Z (a + 1)) F₁ 0)
    (y : FunctorExtGroup (r.X a) F₂ 0) (h₁ : FunctorExtGroup.map g y = FunctorExtGroup.pb (r.π a) e)
    (h₂ : FunctorExtGroup.map f (FunctorExtGroup.pb (r.π (a + 1)) e') = FunctorExtGroup.pb (r.d a) y) :
    FunctorExtGroup.δ h _ a ((r.resolutionCouple F₃).D a 0 a (zero_add _) e) = (r.resolutionCouple F₁).D (a + 1) 0 (a + 1) (zero_add _) e' := by
  have k₁ := congrArg FunctorExtGroup.hom h₁
  have k₂ := congrArg FunctorExtGroup.hom h₂
  rw [FunctorExtGroup.hom_map, FunctorExtGroup.functorExtGroup_hom_pullback] at k₁
  rw [FunctorExtGroup.hom_map, FunctorExtGroup.functorExtGroup_hom_pullback, FunctorExtGroup.functorExtGroup_hom_pullback, d, Category.assoc, Category.assoc] at k₂
  have : Epi (r.π (a + 1)) := (r.ex _).epi_g
  have n := ShortComplex.ShortExact.extClass_naturality (r.ex a) h.se
    ⟨FunctorExtGroup.hom e', FunctorExtGroup.hom y, FunctorExtGroup.hom e, (cancel_epi _).1 k₂, k₁⟩
  have n' : (r.ex a).extClass.comp e' (add_zero 1) = Ext.comp e h.se.extClass (zero_add 1) :=
    (congrArg ((r.ex a).extClass.comp · (add_zero 1)) (Ext.mk₀_addEquiv₀_apply e').symm).trans
      (n.trans (congrArg (Ext.comp · h.se.extClass (zero_add 1)) (Ext.mk₀_addEquiv₀_apply e)))
  rw [D_eq, D_eq]
  exact (Ext.comp_assoc_of_second_deg_zero (r.cls a) e h.se.extClass rfl).trans
    ((congrArg ((r.cls a).comp · rfl) n'.symm).trans
      (Ext.comp_assoc_of_third_deg_zero (r.cls a) (r.ex a).extClass e' rfl).symm)
theorem edge_δ (h : FunctorShortExact f g) (h' : Cx.ComplexShortExact ((r.coupleMapLinear f).row 0) ((r.coupleMapLinear g).row 0)) (a : ℕ) (x) :
    FunctorExtGroup.δ h _ a ((r.resolutionCouple F₃).edge a x) = (r.resolutionCouple F₁).edge (a + 1) (h'.δ a x) := by
  obtain ⟨z, rfl⟩ := Cx.cl_surj _ a x
  obtain ⟨y, w, hy, hw⟩ := h'.lift z
  rw [h'.δ_cl z y w hy hw]
  obtain ⟨e, rfl⟩ := ((r.resolutionCouple F₃).cyc a).surjective z
  obtain ⟨e', rfl⟩ := ((r.resolutionCouple F₁).cyc _).surjective w
  exact (congrArg _ ((r.resolutionCouple F₃).edge_cl a e)).trans
    ((r.D_δ h a e e' y hy (hw.trans (r.resolutionCouple_row_d F₂ 0 a y))).trans ((r.resolutionCouple F₁).edge_cl _ e').symm)
variable {r} in
theorem Proj.shortExact_row_of_projective (hp : r.Proj) (h : FunctorShortExact f g) : Cx.ComplexShortExact ((r.coupleMapLinear f).row 0) ((r.coupleMapLinear g).row 0) :=
  ⟨fun a => FunctorExtGroup.inj₀ h (r.X a), fun a => FunctorExtGroup.ex₂ h (r.X a) 0, fun a x =>
    have := hp a; (FunctorExtGroup.ex₃ h (r.X a) 0 x).1 (FunctorExtGroup.proj _)⟩
def coupleSumHom (F : C ⥤ ModuleCat.{0} R) (J : Type) :
    Couple.Hom (RingHom.id R) ((r.resolutionCouple F).fsum J) (r.resolutionCouple (F ⋙ sf R J)) :=
  Couple.Hom.fsum fun j => r.coupleMapLinear (finsuppInclusion F j)
end Res
def barEqv (F : C ⥤ ModuleCat.{0} R) (q : ℕ) : (barCochainComplex F).H q ≃ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj (ptF C)) F q :=
  (LinearEquiv.ofBijective ((barEv F).H q) ((barEv F).H_bij (barEv_bij F) q)).symm.trans
    (bar_proj.eqv F q)
theorem barEqv_ev (F : C ⥤ ModuleCat.{0} R) (q x) :
    barEqv F q ((barEv F).H q x) = ((bar C).resolutionCouple F).edge q x := congrArg (bar_proj.eqv F q)
  ((LinearEquiv.ofBijective _ ((barEv F).H_bij (barEv_bij F) q)).symm_apply_apply x)
def barMap (G : C' ⥤ C) {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R'}
    (a : ∀ c, F.obj (G.obj c) →ₛₗ[σ] F'.obj c)
    (h : ∀ {c c'} (u : c ⟶ c') x, a c' (F.map (G.map u) x) = F'.map u (a c x)) :
    Cx.Hom σ (barCochainComplex F) (barCochainComplex F') :=
  Cx.altMap (h := barCochainFace_barCochainFace F) (h' := barCochainFace_barCochainFace F') (fun _ =>
    ⟨⟨fun φ s => a _ (φ (s ⋙ G)), fun _ _ => funext fun _ => map_add (a _) _ _⟩,
      fun _ _ => funext fun _ => (a _).map_smulₛₗ _ _⟩) fun _ _ _ => funext fun _ => h _ _
def barChainMapFunctor (G : C' ⥤ C) (a : ℕ) : barChainFunctor C' a ⟶ G ⋙ barChainFunctor C a where
  app _ := TypeCat.ofHom fun z => ⟨z.1 ⋙ G, ⟨fun i => G.map (z.2.app i), fun _ _ f =>
    (G.map_comp _ _).symm.trans ((congrArg G.map ((z.2.naturality f).trans
      (Category.comp_id _))).trans (Category.comp_id _).symm)⟩⟩
  naturality _ _ _ := by
    ext z; exact congrArg (Sigma.mk _) (NatTrans.ext (funext fun i => G.map_comp _ _))
def barGHom (G : C' ⥤ C) : Res.Hom (bar C') ((bar C).wh G) :=
  (barSemisimplicial C).resHom AddCommGrpCat.free (barSemisimplicial C') G (fun a => Z1.map (barChainMapFunctor G a)) (𝟙 _)
    (fun a i => (Z1.map_comp _ _).symm.trans
      (Z1.map_comp (barChainMapFunctor G (a + 1)) (G.whiskerLeft ((barSemisimplicial C).f a i))))
    ((Category.comp_id _).trans (Z1.map_comp (barChainMapFunctor G 0) (G.whiskerLeft (barSemisimplicial C).ε)))
theorem FunctorExtGroup.eval_mapSemilinear {h : C ⥤ Type 1} {F : C ⥤ ModuleCat.{0} R} {F' : C ⥤ ModuleCat.{0} R'}
    (a : ∀ c, F.obj c →ₛₗ[σ] F'.obj c) (e) (c y) (x : FunctorExtGroup (Z1.obj h) F 0) :
    FunctorExtGroup.ev c y (FunctorExtGroup.semilinearMap₂ _ (semiMk_semi a e) x) = a c (FunctorExtGroup.ev c y x) := by
  obtain ⟨u, rfl⟩ := FunctorExtGroup.hom.symm.surjective x
  have : FunctorExtGroup.hom (FunctorExtGroup.semilinearMap₂ _ (semiMk_semi a e) (FunctorExtGroup.hom.symm u)) = u ≫ semiMk a e :=
    (congrArg FunctorExtGroup.hom (Ext.mk₀_comp_mk₀ u _)).trans (FunctorExtGroup.hom.apply_symm_apply _)
  change ((FunctorExtGroup.hom _).app c _).down = a c ((FunctorExtGroup.hom _).app c _).down
  rw [this, AddEquiv.apply_symm_apply]; rfl
section
variable (G : C' ⥤ C) {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R'}
    (a : ∀ c, (G ⋙ F).obj c →ₛₗ[σ] F'.obj c)
    (h : ∀ {c c'} (u : c ⟶ c') x, a c' ((G ⋙ F).map u x) = F'.map u (a c x))
def barψ : Couple.Hom σ ((bar C).resolutionCouple F) ((bar C').resolutionCouple F') :=
  Couple.Hom.comp (σ := RingHom.id R) (K' := (bar C').resolutionCouple (G ⋙ F))
    (((bar C).resolutionCoupleRestrict G F).comp ((barGHom G).resolutionCouplePullback (G ⋙ F))) ((bar C').resolutionCoupleMapSemilinear _ (semiMk_semi a h))
theorem barψ_ev (q : ℕ) (z : FunctorExtGroup (Z1.obj (barChainFunctor C q)) F 0) (s : Fin (q + 1) ⥤ C') :
    FunctorExtGroup.ev (h := barChainFunctor C' q) _ (barChainOverLast s) ((barψ G a h).f 0 q z) =
      a _ (FunctorExtGroup.ev (h := barChainFunctor C q) _ (barChainOverLast (s ⋙ G)) z) :=
  (FunctorExtGroup.eval_mapSemilinear (h := barChainFunctor C' q) a h _ (barChainOverLast s) (FunctorExtGroup.pb (P := Z1.obj (G ⋙ barChainFunctor C q))
    (Z1.map (barChainMapFunctor G q)) (FunctorExtGroup.res G z))).trans (congrArg (a _)
      ((FunctorExtGroup.functorExtGroup_eval_pullback (barChainMapFunctor G q) _ (barChainOverLast s) (FunctorExtGroup.res G z)).trans (FunctorExtGroup.ev_res (h := barChainFunctor C q) G _ _ z)))
theorem barψ_e (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (ptF C)) F q) : (barψ G a h).e q 0 x =
    FunctorExtGroup.semilinearMap₂ (P := FreeAbelianFunctor.obj (ptF C')) _ (semiMk_semi a h) (FunctorExtGroup.res G x) :=
  congrArg (FunctorExtGroup.semilinearMap₂ (P := FreeAbelianFunctor.obj (ptF C')) _ (semiMk_semi a h))
    (FunctorExtGroup.pullback_id₂ (P := FreeAbelianFunctor.obj (ptF C')) (F := G ⋙ F) (FunctorExtGroup.res G x))
theorem barEqv_nat (q x) : barEqv F' q ((barMap G a h).H q x) =
    FunctorExtGroup.semilinearMap₂ (P := FreeAbelianFunctor.obj (ptF C')) _ (semiMk_semi a h) (FunctorExtGroup.res G (barEqv F q x)) := by
  obtain ⟨x, rfl⟩ := ((barEv F).H_bij (barEv_bij F) q).2 x
  have e : (barMap G a h).H q ((barEv F).H q x) = (barEv F').H q (((barψ G a h).row 0).H q x) := by
    obtain ⟨z, rfl⟩ := Cx.cl_surj _ q x
    exact congrArg ((barCochainComplex F').cl q) (Subtype.ext (funext fun s => (barψ_ev G a h q z.1 s).symm))
  refine (congrArg (barEqv F' q) e).trans ((barEqv_ev F' q _).trans ?_)
  refine ((barψ G a h).edge q x).symm.trans ((barψ_e G a h q _).trans ?_)
  rw [barEqv_ev]
end
namespace CoRes
variable {s : CoRes C R} {s' : CoRes C R'}
def step {a : ℕ} (x : (ab R).obj (s.I a) ⟶ (ab R').obj (s'.I a))
    (z : (ab R).obj (s.Z a) ⟶ (ab R').obj (s'.Z a))
    (h : z ≫ (ab R').map (s'.ι a) = (ab R).map (s.ι a) ≫ x) :
    {l // x ≫ (ab R').map (s'.π a) = (ab R).map (s.π a) ≫ l} :=
  have := (s.ex a).se.epi_g
  have e : (ab R).map (s.ι a) ≫ x ≫ (ab R').map (s'.π a) = 0 := by
    rw [← Category.assoc, ← h, Category.assoc, (s'.ex a).w, comp_zero]
  ⟨(s.ex a).se.exact.desc _ e, ((s.ex a).se.exact.g_desc _ e).symm⟩
variable (x : ∀ a, (ab R).obj (s.I a) ⟶ (ab R').obj (s'.I a))
  (z₀ : (ab R).obj (s.Z 0) ⟶ (ab R').obj (s'.Z 0))
  (h₀ : z₀ ≫ (ab R').map (s'.ι 0) = (ab R).map (s.ι 0) ≫ x 0)
  (h : ∀ a, x a ≫ (ab R').map (s'.d a) = (ab R).map (s.d a) ≫ x (a + 1))
def zOf : ∀ a, {z // z ≫ (ab R').map (s'.ι a) = (ab R).map (s.ι a) ≫ x a}
  | 0 => ⟨z₀, h₀⟩
  | a + 1 => ⟨(step _ _ (zOf a).2).1, by
    have : Epi ((ab R).map (s.π a)) := (s.ex a).se.epi_g
    rw [← cancel_epi ((ab R).map (s.π a)), ← Category.assoc, ← (step _ _ _).2, Category.assoc,
      ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
    exact h a⟩
def Hom.mk' (hx : ∀ a, Semi σ (x a)) : Hom σ s s' where
  i := x
  z a := (zOf x z₀ h₀ h a).1
  si := hx
  sz a r := by
    have : Mono ((ab R').map (s'.ι a)) := (s'.ex a).se.mono_f
    have e := (zOf x z₀ h₀ h a).2
    have k : (ab R').map (σ r • 𝟙 _) ≫ (ab R').map (s'.ι a) =
        (ab R').map (s'.ι a) ≫ (ab R').map (σ r • 𝟙 _) := by simp [← Functor.map_comp]
    have k' : (ab R).map (r • 𝟙 _) ≫ (ab R).map (s.ι a) =
        (ab R).map (s.ι a) ≫ (ab R).map (r • 𝟙 _) := by simp [← Functor.map_comp]
    rw [← cancel_mono ((ab R').map (s'.ι a)), Category.assoc, Category.assoc, e, k, reassoc_of% e,
      reassoc_of% k', hx a r]
  hι a := (zOf x z₀ h₀ h a).2
  hπ a := (step _ _ (zOf x z₀ h₀ h a).2).2
end CoRes
def finsuppProjection (F : C ⥤ ModuleCat.{0} R) {J : Type} (j : J) : F ⋙ sf R J ⟶ F where
  app _ := ModuleCat.ofHom (Finsupp.lapply j)
  naturality _ _ _ := rfl
theorem FunctorExtGroup.map_zero' {P : Fab C} {F F' : C ⥤ ModuleCat.{0} R} {q : ℕ} (x : FunctorExtGroup P F q) :
    FunctorExtGroup.map (0 : F ⟶ F') x = 0 :=
  left_eq_add.1 ((congrArg (FunctorExtGroup.mapA · x) (add_zero 0).symm).trans (FunctorExtGroup.mapA_add 0 0 x))
theorem FunctorExtGroup.map_finsuppProjection_sum {P : Fab C} {F : C ⥤ ModuleCat.{0} R} {J : Type} {q : ℕ} (x : J →₀ FunctorExtGroup P F q) (j) :
    FunctorExtGroup.map (finsuppProjection F j) (FunctorExtGroup.sum P F J q x) = x j := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y u v => simp only [map_add, u, v, Finsupp.add_apply]
  | single i x =>
    rw [FunctorExtGroup.sum, Finsupp.lsum_single]
    refine (FunctorExtGroup.mapA_comp _ _ x).symm.trans ?_
    by_cases e : i = j
    · subst e
      rw [Finsupp.single_eq_same, show finsuppInclusion F i ≫ finsuppProjection F i = 𝟙 F by
        ext c y; exact Finsupp.single_eq_same, FunctorExtGroup.mapA_id]
    · rw [Finsupp.single_eq_of_ne' e, show finsuppInclusion F i ≫ finsuppProjection F j = 0 by
        ext c y; exact Finsupp.single_eq_of_ne' e]
      exact FunctorExtGroup.map_zero' x
theorem FunctorExtGroup.sum_inj (P : Fab C) (F : C ⥤ ModuleCat.{0} R) (J : Type) (q : ℕ) :
    Injective (FunctorExtGroup.sum P F J q) := fun x y e => Finsupp.ext fun j =>
  (FunctorExtGroup.map_finsuppProjection_sum x j).symm.trans ((congrArg _ e).trans (FunctorExtGroup.map_finsuppProjection_sum y j))
theorem FunctorExtGroup.map_sum' {P : Fab C} {F F' : C ⥤ ModuleCat.{0} R} {q : ℕ} {J : Type} (s : Finset J)
    (u : J → (F ⟶ F')) (x : FunctorExtGroup P F q) : FunctorExtGroup.map (∑ j ∈ s, u j) x = ∑ j ∈ s, FunctorExtGroup.map (u j) x :=
  map_sum (AddMonoidHom.mk' (fun u : F ⟶ F' => FunctorExtGroup.map u x) fun a b => FunctorExtGroup.mapA_add a b x) u s
theorem FunctorExtGroup.sum_bij (P : Fab C) (F : C ⥤ ModuleCat.{0} R) (J : Type) [Finite J] (q : ℕ) :
    Bijective (FunctorExtGroup.sum P F J q) := ⟨FunctorExtGroup.sum_inj P F J q, fun x => by
  have := Fintype.ofFinite J
  refine ⟨∑ j, Finsupp.single j (FunctorExtGroup.map (finsuppProjection F j) x), ?_⟩
  have e : ∑ j, finsuppProjection F j ≫ finsuppInclusion F j = 𝟙 (F ⋙ sf R J) := by
    ext c y
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact Finsupp.univ_sum_single y
  rw [map_sum, ← FunctorExtGroup.mapA_id x]
  refine Eq.trans ?_ ((FunctorExtGroup.map_sum' _ _ x).symm.trans (congrArg (FunctorExtGroup.map · x) e))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FunctorExtGroup.mapA_id, FunctorExtGroup.sum, Finsupp.lsum_single]
  exact (FunctorExtGroup.mapA_comp _ _ x).symm⟩
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe w w' v v' u u'
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
structure ResolutionWithSyzygies (A : Type u) [Category.{v} A] [Abelian A] where
  X : ℕ → A
  Z : ℕ → A
  π : ∀ a, X a ⟶ Z a
  ι : ∀ a, Z (a + 1) ⟶ X a
  w : ∀ a, ι a ≫ π a = 0
  ex : ∀ a, (ShortComplex.mk _ _ (w a)).ShortExact
namespace ResolutionWithSyzygies
variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
variable (r : ResolutionWithSyzygies A) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
def map : ResolutionWithSyzygies B where
  X a := F.obj (r.X a)
  Z a := F.obj (r.Z a)
  π a := F.map (r.π a)
  ι a := F.map (r.ι a)
  w a := by rw [← F.map_comp, r.w, F.map_zero]
  ex a := (r.ex a).map_of_exact F
def cls [HasExt.{w} A] : ∀ a, Ext.{w} (r.Z 0) (r.Z a) a
  | 0 => Ext.mk₀ (𝟙 _)
  | a + 1 => (cls a).comp (r.ex a).extClass rfl
theorem cls_map [HasExt.{w} A] [HasExt.{w'} B] (a : ℕ) :
    (r.cls a).mapExactFunctor F = (r.map F).cls a := by
  induction a with
  | zero => exact (Ext.mapExactFunctor_mk₀ F _).trans (congrArg Ext.mk₀ (F.map_id _))
  | succ a ih =>
    refine (Ext.mapExactFunctor_comp F _ _ _).trans ?_
    rw [ih, Ext.mapExactFunctor_extClass]; rfl
theorem desc (a : ℕ) {T : A} (φ : r.X a ⟶ T) (h : r.π (a + 1) ≫ r.ι a ≫ φ = 0) :
    ∃ ψ : r.Z a ⟶ T, r.π a ≫ ψ = φ := by
  have : Epi (r.π (a + 1)) := (r.ex _).epi_g
  have : Epi (ShortComplex.mk _ _ (r.w a)).g := (r.ex _).epi_g
  exact ⟨(r.ex a).exact.desc φ (zero_of_epi_comp _ h), (r.ex a).exact.g_desc _ _⟩
def toRes {C : Type 1} [Category.{0} C] (r : ResolutionWithSyzygies (Fab C)) : Res C := ⟨r.X, r.Z, r.π, r.ι, r.w, r.ex⟩
theorem toRes_cls {C : Type 1} [Category.{0} C] (r : ResolutionWithSyzygies (Fab C)) (a : ℕ) : r.toRes.cls a = r.cls a := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (Ext.comp · (r.ex a).extClass rfl) ih
theorem shortExact_kernel_of_epi₂ {P Q : A} (g : P ⟶ Q) [Epi g] :
    (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
  { exact := ShortComplex.exact_kernel g, mono_f := inferInstance, epi_g := inferInstance }
theorem shortExact_kernel_lift {P Q S : A} (g : P ⟶ Q) (k : Q ⟶ S) (w : g ≫ k = 0) (h : (ShortComplex.mk g k w).Exact) :
    (ShortComplex.mk (kernel.ι g) (kernel.lift k g w) (by
      rw [← cancel_mono (kernel.ι k)]; simp)).ShortExact := by
  have e : Epi (kernel.lift k g w) := (ShortComplex.exact_iff_epi_kernel_lift _).1 h
  refine { exact := ?_, mono_f := inferInstance, epi_g := e }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun t ht => kernel.lift g t (by rw [← kernel.lift_ι k g w, ← Category.assoc, ht, zero_comp]))
    (fun t ht => kernel.lift_ι _ _ _) fun t ht m hm => ?_)
  rw [← cancel_mono (kernel.ι g), hm, kernel.lift_ι]
def abelianResolutionOfComplex (X : ℕ → A) (T : A) (d : ∀ a, X (a + 1) ⟶ X a) (ε : X 0 ⟶ T) (dε : d 0 ≫ ε = 0)
    (dd : ∀ a, d (a + 1) ≫ d a = 0) (hε : Epi ε) (h0 : (ShortComplex.mk _ _ dε).Exact)
    (h : ∀ a, (ShortComplex.mk _ _ (dd a)).Exact) : ResolutionWithSyzygies A where
  X := X
  Z a := match a with | 0 => T | 1 => kernel ε | a + 2 => kernel (d a)
  π a := match a with | 0 => ε | 1 => kernel.lift _ _ dε | a + 2 => kernel.lift _ _ (dd a)
  ι a := match a with | 0 => kernel.ι ε | a + 1 => kernel.ι (d a)
  w a := match a with
    | 0 => kernel.condition _
    | 1 => (shortExact_kernel_lift _ _ _ h0).exact.hasHomology |> fun _ => by rw [← cancel_mono (kernel.ι ε)]; simp
    | a + 2 => by rw [← cancel_mono (kernel.ι (d a))]; simp
  ex a := match a with
    | 0 => shortExact_kernel_of_epi₂ ε
    | 1 => shortExact_kernel_lift _ _ _ h0
    | a + 2 => shortExact_kernel_lift _ _ _ (h a)
theorem abelianResolutionOfComplex_comp_eq_d (X : ℕ → A) (T d ε dε dd hε h0 h) (a : ℕ) :
    (abelianResolutionOfComplex X T d ε dε dd hε h0 h).π (a + 1) ≫ (abelianResolutionOfComplex X T d ε dε dd hε h0 h).ι a = d a := by
  cases a <;> exact kernel.lift_ι _ _ _
end ResolutionWithSyzygies
variable {C : Type 1} [Category.{0} C]
theorem cls_hom {r' r : Res C} (φ : Res.Hom r' r) (a : ℕ) :
    (r'.cls a).comp (Ext.mk₀ (φ.z a)) (add_zero a) = (Ext.mk₀ (φ.z 0)).comp (r.cls a) (zero_add a) := by
  induction a with
  | zero => simp [Res.cls]
  | succ a ih =>
    have n := ShortComplex.ShortExact.extClass_naturality (r'.ex a) (r.ex a)
      ⟨φ.z (a + 1), φ.x a, φ.z a, φ.hι a, (φ.hπ a).symm⟩
    refine (Ext.comp_assoc_of_third_deg_zero (r'.cls a) (r'.ex a).extClass _ rfl).trans ?_
    refine (congrArg ((r'.cls a).comp · rfl) n).trans ?_
    refine (Ext.comp_assoc_of_second_deg_zero (r'.cls a) _ (r.ex a).extClass rfl).symm.trans ?_
    refine (congrArg (Ext.comp · (r.ex a).extClass rfl) ih).trans ?_
    exact Ext.comp_assoc _ _ _ _ rfl (by omega)
end CechResolutionComparison
end
end PerfectRingCohomology
end
