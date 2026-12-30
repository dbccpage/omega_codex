import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.HallTypes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat CategoryTheory Limits RamanujanBound Hall
open scoped ModuleCat.Algebra

variable {G G' I J : Type} {V V' U : Values}

variable (U) in
structure Embed (W : I → Mod ℤ V) : Type 1 where
  obj : I → Mod ℤ U
  map (i j : I) : ((W i).M →ₗ[V.R] (W j).M) →+ (obj i).M →ₗ[U.R] (obj j).M
  map_id (i : I) : map i i 1 = 1
  map_comp {i j k : I} (f : (W i).M →ₗ[V.R] (W j).M) (g : (W j).M →ₗ[V.R] (W k).M) : map i k (g ∘ₗ f) = map j k g ∘ₗ map i j f
  exact {i j k : I} {f : (W i).M →ₗ[V.R] (W j).M} {g : (W j).M →ₗ[V.R] (W k).M} : Function.Exact f g → Function.Exact (map i j f) (map j k g)
  rank {i j : I} (f : (W i).M →ₗ[V.R] (W j).M) : (obj j).dim (map i j f).range = (W j).dim f.range
  like {G : Type} (i : I) (ω : G → Module.End V.R (W i).M) : Ops.Like ⟨obj i, fun g => map i i (ω g)⟩ 1 ⟨W i, ω⟩
  onto {i j : I} {f : (W i).M →ₗ[V.R] (W j).M} : (W j).len ≤ (W j).dim f.range → Function.Surjective (map i j f)

abbrev Embed.ops {W : I → Mod ℤ V} (F : Embed U W) (i : I) (ω : G → Module.End V.R (W i).M) : Ops G U := ⟨F.obj i, fun g => F.map i i (ω g)⟩

def toHom {A B : Mod ℤ V} (f : A.M →ₗ[V.R] B.M) : A.toAct.X ⟶ B.toAct.X := ObjectProperty.homMk (ModuleCat.ofHom f)

theorem Ops.ends_eq (X : Ops G V) : X.ends = fun g => toHom (X.op g) := funext fun g => congrArg (toHom (A := X.space) (B := X.space)) (X.act_of g)

theorem Ops.typeOf_toHom (X : Ops G V) : typeOf (X := X.space.toAct.X) (fun g => toHom (X.op g)) = X.type := (congrArg typeOf X.ends_eq).symm.trans X.typeOf_ends

variable {D : Type*} [Category D] [Abelian D] [Length D] [Linear ℚ D]

set_option maxHeartbeats 500000 in
theorem exists_embeds {V : J → Values} {I : J → Type} (W : ∀ j, I j → Mod ℤ (V j)) (E : ∀ j, LenFunctor ℚ (BigLength.finite (V j).R).FullSubcategory D 1) {a b i k}
    (τ : (E a).obj (W a i).toAct.X ⟶ (E b).obj (W b k).toAct.X) : ∃ (U : Values) (F : ∀ j, Embed U (W j)) (f : ((F a).obj i).M →ₗ[U.R] ((F b).obj k).M),
      ((F b).obj k).dim f.range = rank τ ∧ ∀ x y, (E a).map (toHom x) ≫ τ = τ ≫ (E b).map (toHom y) → f ∘ₗ (F a).map i i x = (F b).map k k y ∘ₗ f := by
  obtain ⟨U, h, all, same, ex, type⟩ := exists_copy_with_same_types (X := fun x : Σ j, I j => (E x.1).obj (W x.1 x.2).toAct.X) fun x : Option (Σ j i k, (W j i).M →ₗ[(V j).R] (W j k).M) =>
    x.elim ⟨⟨a, i⟩, ⟨b, k⟩, τ⟩ fun x => ⟨⟨_, x.2.1⟩, ⟨_, x.2.2.1⟩, (E x.1).map (toHom x.2.2.2)⟩
  obtain ⟨f, rel⟩ : ∃ f, h.Rel (i := ⟨a, i⟩) (j := ⟨b, k⟩) τ f := all none
  choose u r using show ∀ j i k x, ∃ f, h.Rel (i := ⟨j, i⟩) (j := ⟨j, k⟩) ((E j).map (toHom x)) f from fun j i k x => all (some ⟨j, i, k, x⟩)
  have eq {j i k x g v} (s : h.Rel (i := ⟨j, i⟩) (j := ⟨j, k⟩) g v) (e : (E j).map (toHom x) = g) : u j i k x = v := same (r j i k x) (e ▸ s)
  have like {G : Type} (j i) (ω : G → Module.End (V j).R (W j i).M) : Ops.Like ⟨h.obj ⟨j, i⟩, fun g => u j i i (ω g)⟩ 1 ⟨W j i, ω⟩ := by
    refine ⟨(type fun g => r j i i (ω g)).trans ?_, fun y z => same (h.act (fun g => r j i i (ω g)) y) ?_⟩
    · rw [← Ops.typeOf_toHom]; exact typeOf_map (E j).toFunctor (fun _ _ => rank_map _) _
    convert h.zero ⟨j, i⟩ ⟨j, i⟩
    rw [show FreeRing.lift (R := End ((E j).obj (W j i).toAct.X)) (fun g => (E j).map (toHom (ω g))) = mapAction (Ops.tuple ⟨W j i, ω⟩).X.toAct.ρ (E j).toFunctor from
      FreeRing.hom_ext fun g => (FreeRing.lift_of ..).trans (congrArg (E j).map (congrFun (Ops.ends_eq ⟨W j i, ω⟩) g).symm)]
    exact (congrArg ((E j).map <| toHom (A := W j i) (B := W j i) ·) z).trans ((E j).toFunctor.map_zero ..)
  refine ⟨U, fun j => ⟨fun i => h.obj ⟨j, i⟩, fun i k => .mk' (u j i k) fun x y => eq (h.add (r j i k x) (r j i k y)) ((E j).toFunctor.map_add (f := toHom x) (g := toHom y)),
    fun i => eq (h.id _) ((E j).toFunctor.map_id _), fun x y => eq (h.comp (r j _ _ x) (r j _ _ y)) ((E j).toFunctor.map_comp (toHom x) (toHom y)), fun {_ _ _ x y} e => ?_,
    fun x => (h.rank (r j _ _ x)).trans ((rank_map (E j).toFunctor _).trans ((one_mul _).trans (rank_hom ..))), like j, fun {_ k x} l v => ?_⟩, f, h.rank rel, fun x y e => ?_⟩
  · exact ex _ (r j _ _ x) (r j _ _ y) <| ShortComplex.Exact.map (S := .mk (toHom x) (toHom y) (congrArg toHom e.linearMap_comp_eq_zero))
      ((BigLength.finite (V j).R).ι.reflects_exact_of_faithful _ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 e)) (E j).toFunctor
  · refine (ex comp_zero (r j _ k x) (h.zero _ ⟨j, k⟩) ((ShortComplex.exact_iff_epi _ rfl).2 ((epi_iff_rank _).2 ?_)) v).1 rfl
    dsimp only
    rw [← rank_id, rank_map (E j).toFunctor, ← (E j).toFunctor.map_id, rank_map (E j).toFunctor, rank_hom, rank_id]
    exact congrArg _ (((W j k).dim_le _).antisymm l)
  · have p := h.comp (r a i i x) rel
    have q := h.comp rel (r b k k y)
    show f ∘ₗ u a i i x = u b k k y ∘ₗ f
    exact same p ((congrArg (h.Rel (i := ⟨a, i⟩) (j := ⟨b, k⟩) · (u b k k y ∘ₗ f)) e).mpr q)

theorem exists_embed (W : I → Mod ℤ V) (W' : J → Mod ℤ V') {i k} (ω : G → Module.End V.R (W i).M) (ω' : G → Module.End V'.R (W' k).M) {η : ℝ}
    (le : ∀ p, Ops.type ⟨_, ω⟩ p ≤ Ops.type ⟨_, ω'⟩ p + η) :
    ∃ (U : Values) (F : Embed U W) (F' : Embed U W') (f : _), (F.ops i ω).IsHom (F'.ops k ω') .univ f ∧ (F.obj i).dim f.ker ≤ η := by
  rw [← Ops.typeOf_toHom, ← Ops.typeOf_toHom] at le
  obtain ⟨g, τ, comm, large⟩ := exists_glued _ _ le
  obtain ⟨U, F, f, e, h⟩ := exists_embeds (V := fun b => cond b V V') (I := fun b => cond b I J) (fun b => b.rec W' W) (fun b => b.rec g.J' g.J) (a := true) (b := false) (i := i) (k := k) τ
  refine ⟨U, F true, F false, f, fun s _ => LinearMap.congr_fun (h _ _ (comm s)), ?_⟩
  have := Mod.dim_map f ⊤
  rw [Submodule.map_top, e, top_inf_eq, Mod.dim_top, show ((F true).obj i).len = 1 * len (W i).toAct.X from ((F true).like i ω).len] at this
  exact show ((F true).obj i).dim f.ker ≤ η by linarith [large.trans_eq this]

theorem Ops.exists_hom (X : Ops G V) (Y : Ops G V') {η : ℝ} (le : ∀ p, X.type p ≤ Y.type p + η) : ∃ (U : Values) (X' Y' : Ops G U) (f : _),
    X'.Like 1 X ∧ Y'.Like 1 Y ∧ X'.IsHom Y' .univ f ∧ X'.space.dim f.ker ≤ η :=
  let ⟨U, F, F', f, h⟩ := exists_embed (fun _ : Unit => X.space) (fun _ : Unit => Y.space) (i := ()) (k := ()) X.op Y.op le
  ⟨U, _, _, f, F.like () X.op, F'.like () Y.op, h⟩

end FormsAsCovers.Summit.Far.Words
