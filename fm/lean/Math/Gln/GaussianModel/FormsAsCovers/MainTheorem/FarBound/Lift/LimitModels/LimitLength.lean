import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.ModuleTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.LiftTypes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational Hall
open FormsAsCovers.Bound.Flat (Values)
open Words (System typeOf typeOf_map toHom)
open scoped NNReal ModuleCat.Algebra
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A G : Type} {V V' : Values} {s s' : ℝ≥0}

section
variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

abbrev onOps : Ops A C ⥤ Ops A D where
  obj X := ⟨F.obj X.obj, (F.map <| X.e ·)⟩
  map f := ⟨F.map f.f, fun a => by simpa using F.congr_map (f.comm a)⟩

variable [Abelian C] [Abelian D]

instance [F.Additive] : (onOps (A := A) F).Additive := ⟨Ops.hom_ext F.map_add⟩

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (onOps (A := A) F) := ⟨fun J _ _ =>
  have : PreservesColimitsOfShape J (onOps F ⋙ Ops.forget A D) := inferInstanceAs (PreservesColimitsOfShape J (Ops.forget A C ⋙ F))
  preservesColimitsOfShape_of_reflects_of_preserves _ (Ops.forget A D)⟩

end

abbrev LimitModel.ops (W : LimitModel) (V : Values) (s : ℝ≥0) : Ops A (Spaces V.R) ⥤ Ops A (Spaces W.U.R) := onOps (W.J V s)

theorem eventually_unit (V s) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, (W.carry (V, s)).c = s := (eventually_sees V s).mono fun _ => And.left

theorem Carry.typeOf_J (F : Carry V V') {X} (ω : G → (X ⟶ X)) : typeOf (X := F.J.obj X) (F.J.map <| ω ·) = (F.c : ℝ) • typeOf ω :=
  typeOf_map F.J (fun _ _ => F.rank_J) ω

section
variable {C : Type*} [Category C] [Abelian C] {X : C} (a : G → (X ⟶ X))

def single : SingleObj (FreeRing G) ⥤ C := ⟨fun _ => X, act (poly a), fun _ => act_one (poly a), fun x y => (act_comp (poly a) y x).symm⟩

instance : (single a).Additive := ⟨map_add (act (poly a)) _ _⟩
theorem additive_mat : (Freyd.matLift (single a)).Additive := ⟨by intros; ext; simp⟩

variable (X) in
def once : Retract X (⨁ fun _ : Unit => X) := ⟨biproduct.ι (fun _ => X) (), biproduct.π _ (), by simp⟩

theorem mat_once (y) : (once X).r ≫ act (poly a) y ≫ (once X).i = (Freyd.matLift (single a)).map (X := ⟨Unit, fun _ => .star _⟩) (Y := ⟨Unit, fun _ => .star _⟩) fun _ _ => y :=
  show _ = mat (poly a) (.of fun _ _ => y) by ext; simp [once, mat]

variable {D E : Type*} [Category D] [Abelian D] [Category E] {Y : D} (b : G → (Y ⟶ Y))

theorem rank_single [SemiLength C] [SemiLength D] {r s : ℝ} (h : r • typeOf a = s • typeOf b) {M N} (f : M ⟶ N) :
    r * rank ((Freyd.matLift (single a)).map f) = s * rank ((Freyd.matLift (single b)).map f) := rank_mat_of_type h (.of fun j i => f i j)

theorem conj_of_mat (J : C ⥤ E) (J' : D ⥤ E) : Conj (fun f => J.map ((Freyd.matLift (single a)).map (X := ⟨Unit, fun _ => .star _⟩) (Y := ⟨Unit, fun _ => .star _⟩) f))
    (fun f => J'.map ((Freyd.matLift (single b)).map f)) → Conj (J.map <| a ·) (J'.map <| b ·) := fun ⟨e, k⟩ =>
  let ⟨e, k⟩ := Conj.split (a := fun y => J.map (act (poly a) y)) (b := fun y => J'.map (act (poly b) y)) ((once X).map _) ((once Y).map _) 1
    (by simp) (by simp) ⟨e, fun y => by simp only [Retract.map_i, Retract.map_r, ← Functor.map_comp, mat_once]; exact k _⟩
  ⟨e, fun g => by simpa using k (.of g)⟩

end

theorem eventually_conj {X : Spaces V.R} {Y : Spaces V'.R} {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (h : (s : ℝ) • typeOf a = (s' : ℝ) • typeOf b) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, Conj ((W.J V s).map <| a ·) ((W.J V' s').map <| b ·) :=
  (eventually_twin _ _ (additive_mat a) (additive_mat b) _ (rank_single a b h)).mono fun W => conj_of_mat a b (W.J V s) (W.J V' s')

theorem eventually_iso {X : Ops G (Spaces V.R)} {Y : Ops G (Spaces V'.R)} (h : (s : ℝ) • typeOf X.e = (s' : ℝ) • typeOf Y.e) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, Nonempty ((W.ops V s).obj X ≅ (W.ops V' s').obj Y) := (eventually_conj h).mono fun _ ⟨e, k⟩ => ⟨Ops.isoMk e k⟩

variable (V) in
def toSpace : (BigLength.finite V.R).FullSubcategory ⥤ Spaces V.R := (isFinite _).lift (ObjectProperty.ι _ ⋙ toQuot _) fun X => serreQuotientLength_obj.trans_ne X.2.ne

instance : (toSpace V).Additive := ⟨ObjectProperty.hom_ext _ (toQuot _).map_add⟩

theorem rank_toSpace {X Y} (f : X ⟶ Y) : rank ((toSpace V).map f) = rank f :=
  (Language.Thick.rank_eq_erank ((toSpace V).map f) f.hom (.refl _)).trans (BigLength.rank_eq f).symm

section
variable {P Q T : FormsAsCovers.Bound.Flat.Mod ℤ V}

def spaceMap (f : P.M →ₗ[V.R] Q.M) : (toSpace V).obj P.toAct.X ⟶ (toSpace V).obj Q.toAct.X := (toSpace V).map (toHom f)

@[simp] theorem spaceMap_one : spaceMap (P := P) (Q := P) 1 = 𝟙 _ := (toSpace V).map_id _
@[simp] theorem spaceMap_zero : spaceMap (P := P) (Q := Q) 0 = 0 := (toSpace V).map_zero ..
theorem spaceMap_add (f g : P.M →ₗ[V.R] Q.M) : spaceMap (f + g) = spaceMap f + spaceMap g := (toSpace V).map_add (f := toHom f) (g := toHom g)
theorem spaceMap_comp (f : P.M →ₗ[V.R] Q.M) (g : Q.M →ₗ[V.R] T.M) : spaceMap (g ∘ₗ f) = spaceMap f ≫ spaceMap g := (toSpace V).map_comp (toHom f) (toHom g)
theorem spaceMap_ext {f g : P.M →ₗ[V.R] Q.M} (h : ∀ x, f x = g x) : spaceMap f = spaceMap g := congrArg _ (LinearMap.ext h)
theorem rank_spaceMap (f : P.M →ₗ[V.R] Q.M) : rank (spaceMap f) = Q.dim f.range := (rank_toSpace _).trans (Words.rank_hom ..)
@[simp] theorem len_toSpace : len ((toSpace V).obj P.toAct.X) = P.len := by simpa [Module.End.one_eq_id] using (congrArg rank spaceMap_one).symm.trans (rank_spaceMap (P := P) (Q := P) 1)

end

abbrev _root_.FormsAsCovers.Summit.Far.Words.Ops.spaces (X : Words.Ops A V) : Ops A (Spaces V.R) := ⟨_, (spaceMap <| X.op ·)⟩

@[simp] theorem typeOf_spaces (X : Words.Ops A V) : typeOf X.spaces.e = X.type :=
  (typeOf_map (toSpace V) (c := 1) (by simp [rank_toSpace]) _).trans ((one_smul ..).trans X.typeOf_toHom)

abbrev _root_.FormsAsCovers.Summit.Far.Words.Ops.IsHom.spaces {X Y : Words.Ops A V} {f} (h : X.IsHom Y .univ f) : X.spaces ⟶ Y.spaces :=
  ⟨spaceMap f, fun a => by simp only [← spaceMap_comp]; exact congrArg _ (LinearMap.ext (h a trivial))⟩

theorem exists_type {X : Spaces V.R} (ω : G → (X ⟶ X)) (s : ℝ≥0) : ∃ (U : _) (Y : Words.Ops G U), Y.type = (s : ℝ) • typeOf ω := by
  obtain ⟨U, h, all, -, -, e⟩ := Words.exists_copy_with_same_types (X := fun _ : Unit => X) fun g => ⟨(), (), ω g⟩
  choose u rel using all
  obtain ⟨_, Y, l⟩ := Words.Ops.exists_scale ⟨h.obj (), u⟩ s.coe_nonneg
  exact ⟨_, Y, l.type.trans (congrArg _ (e rel))⟩

theorem eventually_hom {X : Ops G (Spaces V.R)} {Y : Ops G (Spaces V'.R)} {η : ℝ} (le : ∀ p, s * typeOf X.e p ≤ s' * typeOf Y.e p + η) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, ∃ φ : (W.ops V s).obj X ⟶ (W.ops V' s').obj Y, s * len X.obj ≤ rank φ.f + η := by
  obtain ⟨⟨_, P, p⟩, _, Q, q⟩ := And.intro (exists_type X.e s) (exists_type Y.e s')
  obtain ⟨U, P', Q', f, a, b, hom, ker⟩ := P.exists_hom Q (η := η) (by simpa [p, q])
  replace a : P'.type = (s : ℝ) • typeOf X.e := by simp [a.type, p]
  filter_upwards [eventually_iso (X := X) (Y := P'.spaces) (s := s) (s' := 1) (by rw [typeOf_spaces]; simp [a]),
    eventually_iso (X := Q'.spaces) (Y := Y) (s := 1) (s' := s') (by rw [typeOf_spaces]; simp [b.type, q]), eventually_unit U 1] with W ⟨i⟩ ⟨j⟩ o
  refine ⟨i.hom ≫ (W.ops U 1).map hom.spaces ≫ j.hom, ?_⟩
  have e := congrFun a (.image 1)
  have := P'.space.dim_map f ⊤
  simp [Carry.rank_J, o, rank_spaceMap] at e this ⊢; linarith

theorem tendsto_valueSystemUltrafilter {f : LimitModel → ℝ} {b : ℝ} (l : ∀ᶠ W in valueSystemUltrafilter, |f W| ≤ b) : Tendsto f valueSystemUltrafilter (𝓝 (limUnder valueSystemUltrafilter f)) :=
  let ⟨_, _, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (valueSystemUltrafilter.map f) (l.mono fun _ => abs_le.1); tendsto_nhds_limUnder ⟨_, t⟩

theorem linear_of_nonneg (g : ℝ≥0 →+ ℝ) (pos : ∀ s, 0 ≤ g s) (s : ℝ≥0) : g s = s * g 1 := by
  have mono : Monotone g := fun a b l => by obtain ⟨c, rfl⟩ := exists_add_of_le l; simp [pos]
  have nat (n : ℕ) (x) : g (n * x) = n * g x := by simpa using g.map_nsmul n x
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨n, l⟩ := exists_lt_nsmul p (g 1)
  have a := Nat.floor_le (zero_le (a := n * s))
  have b := (Nat.lt_succ_floor (n * s)).le
  have x := mono ((mul_one _).trans_le a); have y := mono (b.trans (mul_one _).ge)
  simp only [nat] at x y
  rw [← NNReal.coe_le_coe] at a b; rw [nsmul_eq_mul] at l; push_cast at a b y
  have := pos 1
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> refine (lt_of_mul_lt_mul_left ?_ n.cast_nonneg).le <;> nlinarith

variable (A) in
structure Family (C : ℝ≥0) : Type 1 where
  c (V : Values) : Ops A (Spaces V.R) → ℝ
  sylvester (V : Values) : IsSylvester (c V)
  le (V X) : c V X ≤ C * len X.obj

namespace Family
variable {C : ℝ≥0} (f : Family A C) {X : Ops A (Spaces V.R)} {Y : Ops A (Spaces V'.R)}

theorem nonneg (X) : 0 ≤ f.c V X := by
  simpa [(f.sylvester V).zero (isZero_cokernel_of_epi (𝟙 X))] using (f.sylvester V).mono (cokernel.π (𝟙 X)) inferInstance

theorem eventually_le (s X) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, |f.c W.U ((W.ops V s).obj X)| ≤ C * (s * len X.obj) :=
  (eventually_unit V s).mono fun W e => by grw [abs_of_nonneg (f.nonneg _), f.le, len_obj (W.J V s), e]

def limit : Family A C where
  c V X := limUnder valueSystemUltrafilter fun W : LimitModel => f.c W.U ((W.ops V 1).obj X)
  sylvester V := isSylvester_limit (d := fun (W : LimitModel) X => f.c W.U ((W.ops V 1).obj X)) (fun X => tendsto_valueSystemUltrafilter (f.eventually_le 1 X)) fun W =>
    (f.sylvester W.U).comap (W.ops V 1)
  le _ X := le_of_tendsto (tendsto_valueSystemUltrafilter (f.eventually_le 1 X)) ((f.eventually_le 1 X).mono fun _ l => by simpa using le_of_abs_le l)

variable (V) in
theorem tendsto (s : ℝ≥0) (X) : Tendsto (fun W : LimitModel => f.c W.U ((W.ops V s).obj X)) valueSystemUltrafilter (𝓝 (s * f.limit.c V X)) := by
  let g (s) := limUnder valueSystemUltrafilter fun W : LimitModel => f.c W.U ((W.ops V s).obj X)
  have key (s) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, g s = f.limit.c W.U ((W.ops V s).obj X) := (eventually_unit V s).mono fun W e =>
    congrArg lim <| map_congr <| (eventually_iso (X := X) (Y := (W.ops V s).obj X) (s := s) (s' := 1) (by simp [Carry.typeOf_J, e])).mono fun _ i => (f.sylvester _).congr i.some
  have e : g s = s * f.limit.c V X := linear_of_nonneg (.mk' g fun a b => by
    obtain ⟨W, x, y, u, v⟩ := ((key a).and ((key b).and ((eventually_unit V a).and (eventually_unit V b)))).exists
    let P := (W.ops V a).obj X; let Q := (W.ops V b).obj X
    have := preservesBinaryBiproducts_of_preservesBiproducts (Ops.forget A (Spaces W.U.R))
    have t : typeOf (P ⊞ Q).e = typeOf P.e + typeOf Q.e := (typeOf_congr ((Ops.forget ..).mapBiprod P Q) fun _ => by
      apply biprod.hom_ext <;> simp [Ops.Hom.comm]).trans (typeOf_biprod ..)
    rw [x, y, ← (f.limit.sylvester _).sum]
    exact congrArg lim <| map_congr <| (eventually_iso (X := X) (Y := P ⊞ Q) (s := a + b) (s' := 1)
      (by rw [t]; simp [P, Q, Carry.typeOf_J, u, v, add_smul])).mono fun _ i => (f.sylvester _).congr i.some)
    (fun s => let ⟨_, e⟩ := (key s).exists; (f.limit.nonneg _).trans e.ge) s
  exact e ▸ tendsto_valueSystemUltrafilter (f.eventually_le s X)

variable (V) in
theorem tendsto_one (X) : Tendsto (fun W : LimitModel => f.c W.U ((W.ops V 1).obj X)) valueSystemUltrafilter (𝓝 (f.limit.c V X)) := by simpa using f.tendsto V 1 X

theorem limit_le (g : Family A C) {x : ℝ} (h : ∀ ⦃U⦄ (F : Carry V U), F.c = 1 → f.c U ((onOps F.J).obj X) ≤ g.c U ((onOps F.J).obj X) + x) :
    f.limit.c V X ≤ g.limit.c V X + x :=
  le_of_tendsto_of_tendsto (f.tendsto_one V X) ((g.tendsto_one V X).add_const x) ((eventually_unit V 1).mono fun W => h (W.carry (V, 1)))

theorem tendsto_type (s : ℝ≥0) (ω : G → (X ⟶ X)) (p) :
    Tendsto (fun W : LimitModel => lifted (f.c W.U) ((W.ops V s).map <| ω ·) p) valueSystemUltrafilter (𝓝 (s * lifted (f.limit.c V) ω p)) := by
  have t := tendsto_lifted (f.tendsto V s) ω p
  rw [lifted_smul] at t
  exact t.congr fun W => congrFun (lifted_comap (f.sylvester _) (W.ops V s) ω) p

theorem lifted_eq {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (h : ∀ᶠ W : LimitModel in valueSystemUltrafilter, Conj ((W.ops V 1).map <| a ·) ((W.ops V' s).map <| b ·)) :
    lifted (f.limit.c V) a = (s : ℝ) • lifted (f.limit.c V') b := funext fun p => (one_mul _).symm.trans <|
  tendsto_nhds_unique_of_eventuallyEq (f.tendsto_type 1 a p) (f.tendsto_type s b p) (h.mono fun _ ⟨e, k⟩ => congrFun (lifted_congr (f.sylvester _) e k) p)

end Family
end FormsAsCovers.Summit.Far.Lift.Worlds
